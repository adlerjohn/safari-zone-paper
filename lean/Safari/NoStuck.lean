import Safari.Main
import Safari.Rows
import Safari.Statement.Strict
import Safari.Bound.Kernel

/-!
# No strategy reaches unmodelled behaviour

From a fresh Chansey encounter every reachable state has at least one ball and
a catch factor in `1 … 20` (`Inv`), and from such a state no turn is `stuck`.
The same holds from every checkpoint of the table.  Hence `capW0`
(unmodelled behaviour counted as failure) equals `capW` (counted as capture)
for every strategy and horizon, and `MainStatementStrict` and
`MainStatementTableStrict` follow from `main_spec` and `main_table`.
-/

namespace Safari

open BigOperators

/-- What every reachable state of a Chansey encounter satisfies. -/
def Inv (s : SafariState) : Prop := 1 ≤ s.balls ∧ 1 ≤ s.factor ∧ s.factor ≤ 20

theorem inv_init : Inv (initState chansey 30) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem watches_inv {s : SafariState} (hs : Inv s) : Inv (watchesCarefully chansey s).1 := by
  obtain ⟨h1, h2, h3⟩ := hs
  have hF0 : catchFactorInit chansey = 2 := by decide
  unfold watchesCarefully
  simp only [Inv, hF0]
  repeat' split
  all_goals dsimp only; omega

theorem baitFactor_range : ∀ f < 21, 1 ≤ f → 1 ≤ baitFactor f ∧ baitFactor f ≤ 20 := by
  decide

theorem rockFactor_range : ∀ f < 21, 1 ≤ f → 1 ≤ rockFactor f ∧ rockFactor f ≤ 20 := by
  decide

theorem throwBait_inv {s : SafariState} (hs : Inv s) (r : ℕ) : Inv (throwBait s r) :=
  ⟨hs.1, baitFactor_range s.factor (by have := hs.2.2; omega) hs.2.1⟩

theorem throwRock_inv {s : SafariState} (hs : Inv s) (r : ℕ) : Inv (throwRock s r) :=
  ⟨hs.1, rockFactor_range s.factor (by have := hs.2.2; omega) hs.2.1⟩

/-- Every continuation of a turn from an `Inv` state is an `Inv` state. -/
theorem specTurn_inv {maxHP : ℕ} {s : SafariState} (hs : Inv s) {a : Act} {d : Draws}
    {o : Obs} {s' : SafariState} (h : specTurn chansey maxHP s a d = .cont o s') : Inv s' := by
  cases a <;> simp only [specTurn] at h
  · unfold ballTurn at h
    split_ifs at h with h0 _ _ _ hlast
    cases h
    exact watches_inv ⟨by show 1 ≤ s.balls - 1; omega, hs.2⟩
  · unfold baitTurn at h
    split_ifs at h
    cases h
    exact watches_inv (throwBait_inv hs _)
  · unfold rockTurn at h
    split_ifs at h
    cases h
    exact watches_inv (throwRock_inv hs _)
  · cases h

theorem shakeRoot_ne_zero {o : ℕ} (h1 : o ≠ 0) (h2 : o ≤ 254) : shakeRoot o ≠ 0 := by
  unfold shakeRoot
  intro h
  rw [Nat.sqrt_eq_zero, Nat.sqrt_eq_zero, Nat.div_eq_zero_iff] at h
  omega

/-- Every catch factor of an `Inv` state takes the shake path. -/
theorem shakePath_of_le {F : ℕ} (h1 : 1 ≤ F) (h2 : F ≤ 20) : shakePath F = true := by
  have ho : oddsC F ≠ 0 ∧ oddsC F ≤ 254 := by
    interval_cases F <;> decide
  simp only [shakePath, decide_eq_true_eq]
  exact ⟨ho.2, ho.1, shakeRoot_ne_zero ho.1 ho.2⟩

/-- No turn from an `Inv` state is `stuck`. -/
theorem specTurn_ne_stuck {maxHP : ℕ} (hHP : 1 ≤ maxHP) {s : SafariState} (hs : Inv s)
    (a : Act) (d : Draws) : specTurn chansey maxHP s a d ≠ .stuck := by
  cases a <;> simp only [specTurn]
  · rw [ballTurn_path hHP s (by have := hs.1; omega) (shakePath_of_le hs.2.1 hs.2.2)]
    split_ifs <;> simp
  · unfold baitTurn; split_ifs <;> simp
  · unfold rockTurn; split_ifs <;> simp
  · simp

/-- From an `Inv` state, counting `stuck` as failure or as capture gives the
same capture probability, for every strategy, history and horizon. -/
theorem capW0_eq_capW {maxHP : ℕ} (hHP : 1 ≤ maxHP) (σ : Strategy) :
    ∀ T h s, Inv s →
      capW0 (specTurn chansey maxHP) σ T h s = capW (specTurn chansey maxHP) σ T h s := by
  intro T
  induction T with
  | zero => intro h s _; rfl
  | succ T ih =>
    intro h s hs
    simp only [capW0, capW]
    refine congrArg (· / (65536 ^ 5 : ℚ)) (Finset.sum_congr rfl fun d _ => ?_)
    rcases hx : specTurn chansey maxHP s (σ h) d with _ | _ | _ | ⟨o, s'⟩
    · rfl
    · rfl
    · exact absurd hx (specTurn_ne_stuck hHP hs _ _)
    · exact ih _ _ (specTurn_inv hs hx)

/-- **Main theorem, unmodelled behaviour counted as failure.** -/
theorem main_strict : MainStatementStrict := fun maxHP hHP hHP' => by
  obtain ⟨hu, hl⟩ := main_spec maxHP hHP hHP'
  refine ⟨fun σ T => ?_, fun T hT => ?_⟩
  · rw [capW0_eq_capW hHP σ T [] _ inv_init]; exact hu σ T
  · rw [capW0_eq_capW hHP tableStrategy T [] _ inv_init]; exact hl T hT

theorem inv_checkpoint {n F : ℕ} (hn : 1 ≤ n) (hF : F = 2 ∨ F = 3) :
    Inv (checkpoint n F) :=
  ⟨hn, by show 1 ≤ F; omega, by show F ≤ 20; omega⟩

/-- **Every row of the table is optimal, unmodelled behaviour counted as
failure.** -/
theorem main_table_strict : MainStatementTableStrict := by
  intro n F hn1 hn2 hF
  obtain ⟨v, hv⟩ := main_table n F hn1 hn2 hF
  refine ⟨v, fun maxHP hHP hHP' => ?_⟩
  obtain ⟨hu, hl⟩ := hv maxHP hHP hHP'
  have hI := inv_checkpoint hn1 hF
  refine ⟨fun σ T => ?_, fun T hT => ?_⟩
  · rw [capW0_eq_capW hHP σ T [] _ hI]; exact hu σ T
  · rw [capW0_eq_capW hHP _ T [] _ hI]; exact hl T hT

end Safari
