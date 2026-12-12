import Safari.Random
import Safari.NoStuck
import Safari.Statement.History

/-!
# The past does not help at a checkpoint

Two facts give `MainStatementHistory`.

* Every reachable state agrees with what a table player tracks (`HInv`): the
  ball count and the catch factor, a fixed escape factor, and the counters as
  the last message shows them.  After a "watching" message both counters are
  zero, so the hidden state is the checkpoint state (`state_at_checkpoint`),
  and the table player is back at the start of a row (`ctrl_at_checkpoint`).
* The capture probability of a strategy with history `h₀` is that of the
  strategy `h ↦ σ (h₀ ++ h)` with an empty history (`capW_shift0`,
  `capR_shift0`), because later draws do not depend on earlier ones.

So, from a checkpoint reached with history `h₀`, a strategy is a strategy
from the checkpoint state with an empty history, which `main_table` and
`main_random` bound by the table's value, and the table player continuing
from `h₀` plays the table's row from there.
-/

namespace Safari

open BigOperators Finset

/-! ### What every reachable state satisfies -/

/-- A reachable state agrees with what the table player tracks. -/
def HInv (c : Ctrl) (s : SafariState) : Prop :=
  c.balls = s.balls ∧ c.factor = s.factor ∧ s.escape = chanseyE ∧ s.rock ≤ 6 ∧
    s.balls ≤ 30 ∧
    (c.mode = .watching → s.bait = 0 ∧ s.rock = 0) ∧
    (c.mode = .eating → s.rock = 0) ∧
    (c.mode = .angry → s.bait = 0 ∧ s.rock ≠ 0)

theorem HInv.one_zero {c : Ctrl} {s : SafariState} (hI : HInv c s) : s.bait = 0 ∨ s.rock = 0 := by
  obtain ⟨-, -, -, -, -, hw, he, ha⟩ := hI
  cases hm : c.mode
  · exact Or.inl (hw hm).1
  · exact Or.inr (he hm)
  · exact Or.inl (ha hm).1

theorem HInv.angry_iff {c : Ctrl} {s : SafariState} (hI : HInv c s) :
    c.mode = .angry ↔ s.rock ≠ 0 := by
  obtain ⟨-, -, -, -, -, hw, he, ha⟩ := hI
  constructor
  · intro hm; exact (ha hm).2
  · intro hr
    cases hm : c.mode
    · exact absurd (hw hm).2 hr
    · exact absurd (he hm) hr
    · rfl

/-- `HandleAction_WatchesCarefully` from a state with at most one active counter. -/
theorem watches_spec {X : SafariState} (hX : X.bait = 0 ∨ X.rock = 0) :
    (watchesCarefully chansey X).1.balls = X.balls ∧
    (watchesCarefully chansey X).1.escape = X.escape ∧
    (watchesCarefully chansey X).1.rock ≤ X.rock ∧
    (watchesCarefully chansey X).1.factor =
      (if X.rock ≠ 0 ∧ X.rock - 1 = 0 then catchFactorInit chansey else X.factor) ∧
    (X.rock ≠ 0 → ((watchesCarefully chansey X).2 = .watching ↔ X.rock - 1 = 0)) ∧
    ((watchesCarefully chansey X).2 = .watching →
      (watchesCarefully chansey X).1.bait = 0 ∧ (watchesCarefully chansey X).1.rock = 0) ∧
    ((watchesCarefully chansey X).2 = .eating → (watchesCarefully chansey X).1.rock = 0) ∧
    ((watchesCarefully chansey X).2 = .angry →
      (watchesCarefully chansey X).1.bait = 0 ∧ (watchesCarefully chansey X).1.rock ≠ 0) := by
  unfold watchesCarefully
  by_cases hr : X.rock = 0
  · by_cases hb : X.bait = 0
    · simp [hr, hb]
    · by_cases hb1 : X.bait - 1 = 0 <;> simp [hr, hb, hb1]
  · have hb : X.bait = 0 := by omega
    by_cases hk : X.rock - 1 = 0
    · simp [hr, hb, hk]
    · simp [hr, hb, hk]

theorem throwRock_rock {s : SafariState} (hs : s.rock ≤ 6) (r : ℕ) :
    2 ≤ (throwRock s r).rock ∧ (throwRock s r).rock ≤ 6 := by
  have h1 : u8 (s.rock + (r % 5 + 2)) = s.rock + (r % 5 + 2) := Nat.mod_eq_of_lt (by omega)
  simp only [throwRock, h1]
  by_cases hc : s.rock + (r % 5 + 2) > 6
  · simp only [hc, if_true]; omega
  · simp only [hc, if_false]; omega

/-! ### What the table player tracks -/

theorem ctrlStep_balls (c : Ctrl) (o : Obs) :
    (ctrlStep c o).balls = if o.act = .ball then c.balls - 1 else c.balls := by
  unfold ctrlStep
  by_cases hw : o.msg = .watching <;> simp [hw]

theorem ctrlStep_mode (c : Ctrl) (o : Obs) : (ctrlStep c o).mode = o.msg := by
  unfold ctrlStep
  by_cases hw : o.msg = .watching <;> simp [hw]

theorem ctrlStep_factor_ball (c : Ctrl) (o : Obs) (ho : o.act = .ball) :
    (ctrlStep c o).factor =
      if c.mode = .angry ∧ o.msg = .watching then catchFactorInit chansey else c.factor := by
  unfold ctrlStep
  by_cases hw : o.msg = .watching <;> simp [hw, ho]

theorem ctrlStep_factor_bait (c : Ctrl) (o : Obs) (ho : o.act = .bait) :
    (ctrlStep c o).factor = baitFactor c.factor := by
  unfold ctrlStep
  by_cases hw : o.msg = .watching <;> simp [hw, ho]

theorem ctrlStep_factor_rock (c : Ctrl) (o : Obs) (ho : o.act = .rock) :
    (ctrlStep c o).factor = rockFactor c.factor := by
  unfold ctrlStep
  by_cases hw : o.msg = .watching <;> simp [hw, ho]

/-- After a "watching" message the table player is at the start of a row. -/
theorem ctrlStep_watching (c : Ctrl) (o : Obs) (hw : o.msg = .watching) :
    ctrlStep c o = ctrlAt (ctrlStep c o).balls (ctrlStep c o).factor := by
  unfold ctrlStep ctrlAt
  simp [hw]

theorem ctrlAfter_snoc (h : List Obs) (o : Obs) :
    ctrlAfter (h ++ [o]) = ctrlStep (ctrlAfter h) o := by
  simp [ctrlAfter, List.foldl_append]

/-! ### The invariant -/

/-- One turn preserves `HInv`. -/
theorem HInv.step {maxHP : ℕ} {c : Ctrl} {s : SafariState} (hI : HInv c s) {a : Act}
    {d : Draws} {o : Obs} {s' : SafariState}
    (h : specTurn chansey maxHP s a d = .cont o s') : HInv (ctrlStep c o) s' := by
  have h01 := hI.one_zero
  have hang := hI.angry_iff
  obtain ⟨hb, hf, he, hr6, hb30, -, -, -⟩ := hI
  cases a <;> simp only [specTurn] at h
  · unfold ballTurn at h
    split_ifs at h with h0
    cases h
    obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8⟩ :=
      watches_spec (X := { s with balls := s.balls - 1 }) h01
    dsimp only at w1 w2 w3 w4 w5
    have hcond : (c.mode = .angry ∧
        (watchesCarefully chansey { s with balls := s.balls - 1 }).2 = .watching) ↔
        (s.rock ≠ 0 ∧ s.rock - 1 = 0) := by
      constructor
      · rintro ⟨hm, hw⟩
        have hr := hang.mp hm
        exact ⟨hr, (w5 hr).mp hw⟩
      · rintro ⟨hr, hk⟩
        exact ⟨hang.mpr hr, (w5 hr).mpr hk⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ctrlStep_balls, w1, hb]; rfl
    · rw [ctrlStep_factor_ball _ _ rfl, w4, hf]
      by_cases hc : s.rock ≠ 0 ∧ s.rock - 1 = 0
      · rw [if_pos (hcond.mpr hc), if_pos hc]
      · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc]
    · rw [w2]; exact he
    · omega
    · omega
    · rw [ctrlStep_mode]; exact w6
    · rw [ctrlStep_mode]; exact w7
    · rw [ctrlStep_mode]; exact w8
  · unfold baitTurn at h
    split_ifs at h
    cases h
    obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8⟩ :=
      watches_spec (X := throwBait s d.2.1.val) (Or.inr rfl)
    have hr0 : (throwBait s d.2.1.val).rock = 0 := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ctrlStep_balls, w1, hb]; rfl
    · rw [ctrlStep_factor_bait _ _ rfl, w4, hr0, hf]; rfl
    · rw [w2]; exact he
    · omega
    · rw [w1]; exact hb30
    · rw [ctrlStep_mode]; exact w6
    · rw [ctrlStep_mode]; exact w7
    · rw [ctrlStep_mode]; exact w8
  · unfold rockTurn at h
    split_ifs at h
    cases h
    obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8⟩ :=
      watches_spec (X := throwRock s d.2.1.val) (Or.inl rfl)
    obtain ⟨hk2, hk6⟩ := throwRock_rock hr6 d.2.1.val
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ctrlStep_balls, w1, hb]; rfl
    · rw [ctrlStep_factor_rock _ _ rfl, w4, if_neg (by omega), hf]; rfl
    · rw [w2]; exact he
    · omega
    · rw [w1]; exact hb30
    · rw [ctrlStep_mode]; exact w6
    · rw [ctrlStep_mode]; exact w7
    · rw [ctrlStep_mode]; exact w8
  · cases h

/-- Every reachable state satisfies `HInv` and `Inv`. -/
theorem reach_inv {maxHP : ℕ} {h : List Obs} {s : SafariState} (hR : Reach maxHP h s) :
    HInv (ctrlAfter h) s ∧ Inv s := by
  induction hR with
  | init =>
    refine ⟨⟨rfl, rfl, rfl, by decide, by decide, fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩, inv_init⟩
    · intro hm; simp [ctrlAfter, ctrlStart] at hm
    · intro hm; simp [ctrlAfter, ctrlStart] at hm
  | step _ hs ih =>
    exact ⟨by rw [ctrlAfter_snoc]; exact ih.1.step hs, specTurn_inv ih.2 hs⟩

theorem mode_at_checkpoint {h : List Obs} (hck : AtCheckpoint h) :
    (ctrlAfter h).mode = .watching := by
  rcases List.eq_nil_or_concat h with rfl | ⟨L, o, rfl⟩
  · rfl
  · rw [List.concat_eq_append] at hck ⊢
    rw [ctrlAfter_snoc, ctrlStep_mode]
    exact hck o (by simp)

/-- At a checkpoint the table player is at the start of the row of the current
ball count and catch factor. -/
theorem ctrl_at_checkpoint {h : List Obs} (hck : AtCheckpoint h) :
    ctrlAfter h = ctrlAt (ctrlAfter h).balls (ctrlAfter h).factor := by
  rcases List.eq_nil_or_concat h with rfl | ⟨L, o, rfl⟩
  · rfl
  · rw [List.concat_eq_append] at hck ⊢
    rw [ctrlAfter_snoc]
    exact ctrlStep_watching _ o (hck o (by simp))

/-- At a checkpoint the hidden state is the checkpoint state of the ball count
and catch factor the table player tracks. -/
theorem state_at_checkpoint {maxHP : ℕ} {h : List Obs} {s : SafariState}
    (hR : Reach maxHP h s) (hck : AtCheckpoint h) :
    s = checkpoint (ctrlAfter h).balls (ctrlAfter h).factor := by
  obtain ⟨⟨hb, hf, he, -, -, hw, -, -⟩, -⟩ := reach_inv hR
  obtain ⟨h0, h1⟩ := hw (mode_at_checkpoint hck)
  obtain ⟨b, f, e, ba, r⟩ := s
  simp only [checkpoint, SafariState.mk.injEq]
  exact ⟨hb.symm, hf.symm, he, h0, h1⟩

/-! ### Shifting the history -/

/-- A strategy with history `h₀` plays like the strategy `τ` with the empty
history, if `τ h = σ (h₀ ++ h)`; their capture probabilities agree. -/
theorem capW_shift {S : Type} (turn : S → Act → Draws → Step S) (σ τ : Strategy)
    (h₀ : List Obs) (hστ : ∀ h, σ (h₀ ++ h) = τ h) :
    ∀ T h s, capW turn σ T (h₀ ++ h) s = capW turn τ T h s := by
  intro T
  induction T with
  | zero => intro h s; rfl
  | succ T ih =>
    intro h s
    have hk : (fun o s' => capW turn σ T (h₀ ++ h ++ [o]) s') =
        (fun o s' => capW turn τ T (h ++ [o]) s') := by
      funext o s'; rw [List.append_assoc]; exact ih _ _
    rw [capW_succ, capW_succ, hστ, hk]

theorem capW_shift0 {S : Type} (turn : S → Act → Draws → Step S) (σ : Strategy)
    (h₀ : List Obs) (T : ℕ) (s : S) :
    capW turn σ T h₀ s = capW turn (fun h => σ (h₀ ++ h)) T [] s := by
  have := capW_shift turn σ (fun h => σ (h₀ ++ h)) h₀ (fun _ => rfl) T [] s
  rwa [List.append_nil] at this

/-- A randomized strategy with history `h₀`, as one with the empty history. -/
def RStrategy.shift (σ : RStrategy) (h₀ : List Obs) : RStrategy :=
  ⟨fun h a => σ.prob (h₀ ++ h) a, fun _ a => σ.prob_nonneg _ a, fun _ => σ.prob_sum _⟩

theorem capR_shift {S : Type} (turn : S → Act → Draws → Step S) (σ : RStrategy)
    (h₀ : List Obs) : ∀ T h s, capR turn σ T (h₀ ++ h) s = capR turn (σ.shift h₀) T h s := by
  intro T
  induction T with
  | zero => intro h s; rfl
  | succ T ih =>
    intro h s
    have hk : (fun o s' => capR turn σ T (h₀ ++ h ++ [o]) s') =
        (fun o s' => capR turn (σ.shift h₀) T (h ++ [o]) s') := by
      funext o s'; rw [List.append_assoc]; exact ih _ _
    simp only [capR, hk]
    rfl

theorem capR_shift0 {S : Type} (turn : S → Act → Draws → Step S) (σ : RStrategy)
    (h₀ : List Obs) (T : ℕ) (s : S) :
    capR turn σ T h₀ s = capR turn (σ.shift h₀) T [] s := by
  have := capR_shift turn σ h₀ T [] s
  rwa [List.append_nil] at this

/-! ### The theorem -/

/-- **The past does not help at a checkpoint.** -/
theorem main_history : MainStatementHistory := by
  intro maxHP hHP _ h₀ s hR hck
  have hs := state_at_checkpoint hR hck
  refine ⟨hs, fun hF => ?_⟩
  obtain ⟨⟨hb, -, -, -, hb30, -, -, -⟩, hInv⟩ := reach_inv hR
  have hn1 : 1 ≤ (ctrlAfter h₀).balls := hb ▸ hInv.1
  have hn2 : (ctrlAfter h₀).balls ≤ 30 := hb ▸ hb30
  obtain ⟨x, hx, hl⟩ := row_cert hn1 hn2 hF
  obtain ⟨hk, hf, he, -⟩ := check_parts cert30_ok
  have htab : (fun h => tableStrategy (h₀ ++ h)) =
      tableStrategyAt (ctrlAfter h₀).balls (ctrlAfter h₀).factor := by
    funext h
    simp only [tableStrategy, tableStrategyAt, List.foldl_append]
    rw [← ctrl_at_checkpoint hck]
    rfl
  have hT : capW (specTurn chansey maxHP) tableStrategy Tmax h₀ s = x := by
    rw [capW_shift0, htab, hs]
    exact hl maxHP hHP Tmax le_rfl
  have hcp : checkpoint (ctrlAfter h₀).balls (ctrlAfter h₀).factor =
      emb ⟨(ctrlAfter h₀).balls, (ctrlAfter h₀).factor, .bt⟩ 0 := rfl
  refine ⟨fun σ T => ?_, fun σ T => ?_⟩
  · rw [hT, capW_shift0, hs, hcp]
    exact upper_at hHP hk hf he (row_scope hn2 hF) hx _ T
  · rw [hT, capR_shift0, hs, hcp]
    exact upper_at_R hHP hk hf he (row_scope hn2 hF) hx _ T

end Safari
