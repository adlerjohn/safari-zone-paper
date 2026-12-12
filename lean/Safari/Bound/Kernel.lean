import Safari.Bound.Instance
import SafariCompute.Kernel

/-!
# The closed-form kernel equals the draw-counting definition

The generic theory defines the per-turn probabilities by averaging over all
`65536^5` draw vectors.  Here they are evaluated in closed form: the flee roll
depends only on the first draw, the shake checks are a short-circuit prefix of
the other four, and the bait/rock roll depends only on the second draw mod 5.
-/

namespace Safari

open BigOperators Finset

/-! ### Sums over a single 16-bit draw -/

theorem sum_fin_lt (b : ℕ) (hb : b ≤ 65536) (A B : ℚ) :
    ∑ x : Fin 65536, (if x.val < b then A else B) = b * A + (65536 - b : ℕ) * B := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h1 : #{x : Fin 65536 | x.val < b} = b := by
    rw [Fin.card_filter_val_lt]; omega
  have h2 : #{x : Fin 65536 | ¬ x.val < b} = 65536 - b := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
      Finset.card_univ, Fintype.card_fin, h1]
  rw [h1, h2]

theorem sum_fin_const (A : ℚ) : ∑ _x : Fin 65536, A = 65536 * A := by
  simp

/-- The shake loop: `j` checks pass and the next fails, or all four pass. -/
theorem shake_sum (b : ℕ) (hb : b ≤ 65536) (g : ℕ → ℚ) :
    ∑ y : Fin 65536 × Fin 65536 × Fin 65536 × Fin 65536,
        g (shakeCount b y.1.val y.2.1.val y.2.2.1.val y.2.2.2.val) =
      ((65536 - b) * 65536 ^ 3 : ℕ) * g 0 + (b * (65536 - b) * 65536 ^ 2 : ℕ) * g 1 +
        (b ^ 2 * (65536 - b) * 65536 : ℕ) * g 2 + (b ^ 3 * (65536 - b) : ℕ) * g 3 +
        (b ^ 4 : ℕ) * g 4 := by
  simp only [Fintype.sum_prod_type, shakeCount, apply_ite g, Finset.sum_ite_irrel,
    sum_fin_const]
  simp only [sum_fin_lt b hb]
  push_cast [Nat.cast_sub hb]
  ring

/-- Counts of `r % 5` over the 65536 draws. -/
theorem roll_card (m : ℕ) (hm : m < 5) :
    #{x : Fin 65536 | x.val % 5 = m} = if m = 0 then 13108 else 13107 := by
  interval_cases m <;> native_decide

theorem roll_sum (g : ℕ → ℚ) :
    ∑ x : Fin 65536, g (x.val % 5) =
      13108 * g 0 + 13107 * g 1 + 13107 * g 2 + 13107 * g 3 + 13107 * g 4 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Fin 65536 => x.val % 5)
    (t := Finset.range 5) (fun x _ => by simp; omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have key : ∀ m < 5, ∑ x ∈ univ.filter (fun x : Fin 65536 => x.val % 5 = m), g (x.val % 5) =
      (#{x : Fin 65536 | x.val % 5 = m} : ℚ) * g m := by
    intro m _
    rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.1 hx).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [key 0 (by norm_num), key 1 (by norm_num), key 2 (by norm_num), key 3 (by norm_num),
    key 4 (by norm_num), roll_card 0 (by norm_num), roll_card 1 (by norm_num),
    roll_card 2 (by norm_num), roll_card 3 (by norm_num), roll_card 4 (by norm_num)]
  norm_num

/-! ### The flee roll -/

theorem flee_card_all : ∀ K : Fin 256,
    #{x : Fin 65536 | u8 (x.val % 100) < K.val} = fleeLevelCnt K.val := by
  native_decide

theorem fleeLevel_mul_lt (s : SafariState) : u8 (fleeLevel s * 5) < 256 := Nat.mod_lt _ (by norm_num)

theorem flee_card (s : SafariState) : #{x : Fin 65536 | fleeCheck s x.val = true} = fleeCnt s := by
  have := flee_card_all ⟨_, fleeLevel_mul_lt s⟩
  simpa [fleeCheck, fleeCnt] using this

theorem fleeCnt_le (s : SafariState) : fleeCnt s ≤ 65536 := by
  unfold fleeCnt fleeLevelCnt; split_ifs <;> omega

theorem flee_sum (s : SafariState) (g : Bool → ℚ) :
    ∑ x : Fin 65536, g (fleeCheck s x.val) =
      (fleeCnt s : ℚ) * g true + ((65536 - fleeCnt s : ℕ) : ℚ) * g false := by
  have h : ∀ x : Fin 65536, g (fleeCheck s x.val) =
      if fleeCheck s x.val = true then g true else g false := by
    intro x; cases fleeCheck s x.val <;> rfl
  have hc : #{x : Fin 65536 | ¬ fleeCheck s x.val = true} = 65536 - fleeCnt s := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
      Finset.card_univ, Fintype.card_fin, flee_card]
  simp_rw [h]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    flee_card, hc]

/-! ### The ball odds and the shake threshold -/

theorem ballOdds_eq (F maxHP : ℕ) (h : 1 ≤ maxHP) : ballOdds F maxHP = oddsC F := by
  unfold oddsC ballOdds
  simp only []
  have h1 : maxHP * 3 - maxHP * 2 = maxHP := by omega
  rw [h1, Nat.mul_div_mul_right _ _ (by omega : 0 < maxHP)]
  norm_num

theorem shakeThreshold_le : ∀ o : Fin 255, 1 ≤ o.val → shakeThreshold o.val ≤ 65536 := by
  native_decide

theorem thr_le (F : ℕ) (hp : shakePath F = true) : thr F ≤ 65536 := by
  simp only [shakePath, decide_eq_true_eq] at hp
  exact shakeThreshold_le ⟨oddsC F, by omega⟩ (by simp; omega)

/-! ### Pointwise shape of the turn helpers -/

theorem emb_balls (c : Ctx) (v : Fin 6) : (emb c v).balls = c.n := by
  cases h : c.k <;> simp [emb, h]

theorem emb_factor (c : Ctx) (v : Fin 6) : (emb c v).factor = c.F := by
  cases h : c.k <;> simp [emb, h]

theorem throwBait_mod (s : SafariState) (r : ℕ) : throwBait s r = throwBait s (r % 5) := by
  simp [throwBait, Nat.mod_mod]

theorem throwRock_mod (s : SafariState) (r : ℕ) : throwRock s r = throwRock s (r % 5) := by
  simp [throwRock, Nat.mod_mod]

/-- Ball turn on the shake path. -/
theorem ballTurn_path {maxHP : ℕ} (hHP : 1 ≤ maxHP) (s : SafariState) (hb : s.balls ≠ 0)
    (hp : shakePath s.factor = true) (d : Draws) :
    ballTurn chansey maxHP s d =
      if hk : shakeCount (thr s.factor) d.2.1.val d.2.2.1.val d.2.2.2.1.val d.2.2.2.2.val < 4 then
        if s.balls - 1 = 0 then .over
        else if fleeCheck s d.1.val then .over
        else .cont ⟨.ball, some ⟨_, hk⟩, (watchesCarefully chansey { s with balls := s.balls - 1 }).2⟩
          (watchesCarefully chansey { s with balls := s.balls - 1 }).1
      else .caught := by
  simp only [shakePath, decide_eq_true_eq] at hp
  have ho := ballOdds_eq s.factor maxHP hHP
  unfold ballTurn thr
  rw [if_neg hb, ho, if_neg (by omega), if_neg (by omega)]

/-- Ball turn off the shake path (no balls, outright capture, or degenerate odds). -/
theorem ballTurn_val_off {maxHP : ℕ} (hHP : 1 ≤ maxHP) (s : SafariState)
    (hp : s.balls = 0 ∨ shakePath s.factor = false) (d : Draws) (k : Obs → SafariState → ℚ) :
    stepVal k (ballTurn chansey maxHP s d) = 1 := by
  have ho := ballOdds_eq s.factor maxHP hHP
  unfold ballTurn
  rcases hp with hb | hp
  · simp [hb, stepVal]
  · simp only [shakePath, decide_eq_false_iff_not, not_and_or, not_not] at hp
    rw [ho]
    split_ifs <;> simp_all [stepVal] <;> omega

/-- A function of a ball turn's outcome on the shake path, indexed by the flee
draw and the shake count. -/
def ballPhi (s : SafariState) (φ : Step SafariState → ℚ) (x : Fin 65536) (j : ℕ) : ℚ :=
  if hj : j < 4 then
    φ (if s.balls - 1 = 0 then .over
      else if fleeCheck s x.val then .over
      else .cont ⟨.ball, some ⟨j, hj⟩, (watchesCarefully chansey { s with balls := s.balls - 1 }).2⟩
        (watchesCarefully chansey { s with balls := s.balls - 1 }).1)
  else φ .caught

theorem sum_ballTurn_path {maxHP : ℕ} (hHP : 1 ≤ maxHP) (s : SafariState) (hb : s.balls ≠ 0)
    (hp : shakePath s.factor = true) (φ : Step SafariState → ℚ) :
    ∑ d : Draws, φ (ballTurn chansey maxHP s d) =
      ∑ x : Fin 65536,
        (((65536 - thr s.factor) * 65536 ^ 3 : ℕ) * ballPhi s φ x 0 +
          (thr s.factor * (65536 - thr s.factor) * 65536 ^ 2 : ℕ) * ballPhi s φ x 1 +
          (thr s.factor ^ 2 * (65536 - thr s.factor) * 65536 : ℕ) * ballPhi s φ x 2 +
          (thr s.factor ^ 3 * (65536 - thr s.factor) : ℕ) * ballPhi s φ x 3 +
          (thr s.factor ^ 4 : ℕ) * ballPhi s φ x 4) := by
  have hpt : ∀ d : Draws, φ (ballTurn chansey maxHP s d) =
      ballPhi s φ d.1 (shakeCount (thr s.factor) d.2.1.val d.2.2.1.val d.2.2.2.1.val
        d.2.2.2.2.val) := by
    intro d
    rw [ballTurn_path hHP s hb hp d, ballPhi]
    split <;> rfl
  simp_rw [hpt]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact shake_sum (thr s.factor) (thr_le _ hp) (ballPhi s φ x)

/-! ### Immediate capture probability -/

theorem sum_draws_const (A : ℚ) : ∑ _d : Draws, A = 65536 ^ 5 * A := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast; ring

theorem ballPhi_stepVal0 (s : SafariState) (x : Fin 65536) (j : ℕ) :
    ballPhi s (stepVal (fun _ _ => 0)) x j = if j < 4 then 0 else 1 := by
  unfold ballPhi
  split_ifs <;> simp [stepVal]

theorem rew_eq {maxHP : ℕ} (hHP : 1 ≤ maxHP) (c : Ctx) (v : Fin 6) (a : Act) :
    rew (specTurn chansey maxHP) (emb c v) a = rewF c v a := by
  cases a
  · simp only [rew, specTurn, rewF]
    by_cases hn : c.n = 0
    · rw [if_pos hn]
      simp_rw [ballTurn_val_off hHP (emb c v) (Or.inl (by rw [emb_balls]; exact hn))]
      rw [sum_draws_const]; field_simp
    · rw [if_neg hn]
      by_cases hp : shakePath c.F = true
      · rw [if_pos hp]
        have hb : (emb c v).balls ≠ 0 := by rw [emb_balls]; exact hn
        have hp' : shakePath (emb c v).factor = true := by rw [emb_factor]; exact hp
        rw [sum_ballTurn_path hHP _ hb hp']
        simp only [ballPhi_stepVal0, emb_factor]
        norm_num only
        rw [sum_fin_const, pCatch]
        field_simp
        simp only [ite_true, ite_false]
        ring
      · rw [if_neg hp]
        simp_rw [ballTurn_val_off hHP (emb c v)
          (Or.inr (by rw [emb_factor]; simpa using hp))]
        rw [sum_draws_const]; field_simp
  · simp only [rew, specTurn, rewF]
    have : ∀ d, stepVal (fun _ _ => (0:ℚ)) (baitTurn chansey (emb c v) d) = 0 := by
      intro d; unfold baitTurn; split_ifs <;> rfl
    simp [this]
  · simp only [rew, specTurn, rewF]
    have : ∀ d, stepVal (fun _ _ => (0:ℚ)) (rockTurn chansey (emb c v) d) = 0 := by
      intro d; unfold rockTurn; split_ifs <;> rfl
    simp [this]
  · simp [rew, specTurn, rewF, stepVal]

/-! ### Transition weights -/

theorem ballTurn_off_cases {maxHP : ℕ} (hHP : 1 ≤ maxHP) (s : SafariState)
    (hp : s.balls = 0 ∨ shakePath s.factor = false) (d : Draws) :
    ballTurn chansey maxHP s d = .stuck ∨ ballTurn chansey maxHP s d = .caught := by
  have ho := ballOdds_eq s.factor maxHP hHP
  unfold ballTurn
  rcases hp with hb | hp
  · simp [hb]
  · simp only [shakePath, decide_eq_false_iff_not, not_and_or, not_not] at hp
    rw [ho]
    split_ifs <;> simp_all <;> omega

theorem ballPhi_contInd (c : Ctx) (o : Obs) (v' : Fin 6) (s : SafariState)
    (x : Fin 65536) (j : ℕ) :
    ballPhi s (contInd idx next c .ball o v') x j =
      if hj : j < 4 then
        (if s.balls - 1 = 0 then 0
         else if fleeCheck s x.val then 0
         else if (⟨.ball, some ⟨j, hj⟩,
              (watchesCarefully chansey { s with balls := s.balls - 1 }).2⟩ : Obs) = o ∧
            idx (next c .ball o) (watchesCarefully chansey { s with balls := s.balls - 1 }).1 = v'
          then 1 else 0)
      else 0 := by
  unfold ballPhi
  split_ifs <;> simp_all [contInd]

theorem sum_flee_ite (s : SafariState) (K : ℚ) :
    ∑ x : Fin 65536, (if fleeCheck s x.val = true then (0:ℚ) else K) =
      ((65536 - fleeCnt s : ℕ) : ℚ) * K := by
  have := flee_sum s (fun b => if b = true then (0:ℚ) else K)
  simpa using this

set_option maxHeartbeats 800000 in
theorem kern_ball {maxHP : ℕ} (hHP : 1 ≤ maxHP) (c : Ctx) (v : Fin 6) (o : Obs) (v' : Fin 6) :
    kern (specTurn chansey maxHP) emb idx next c v .ball o v' = kernF c v .ball o v' := by
  simp only [kern, specTurn, kernF]
  by_cases hpath : 2 ≤ c.n ∧ shakePath c.F = true
  · rw [if_pos hpath]
    obtain ⟨hn, hp⟩ := hpath
    have hb : (emb c v).balls ≠ 0 := by rw [emb_balls]; omega
    have hb1 : (emb c v).balls - 1 ≠ 0 := by rw [emb_balls]; omega
    have hp' : shakePath (emb c v).factor = true := by rw [emb_factor]; exact hp
    rw [sum_ballTurn_path hHP _ hb hp']
    simp only [ballPhi_contInd, hb1, if_false, emb_factor]
    simp only [show (0:ℕ) < 4 from by norm_num, show (1:ℕ) < 4 from by norm_num,
      show (2:ℕ) < 4 from by norm_num, show (3:ℕ) < 4 from by norm_num,
      show ¬ (4:ℕ) < 4 from by norm_num, dite_true, dite_false, mul_zero, add_zero]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_flee_ite]
    obtain ⟨act, sh, msg⟩ := o
    rcases sh with _ | j
    · simp
    · fin_cases j <;>
        simp only [ballSucc, pShake, surv, Obs.mk.injEq, Option.some.injEq, Fin.mk.injEq,
          Fin.isValue, emb_factor] <;>
        simp only [true_and, false_and, and_false, ite_false, if_false, mul_zero, zero_add,
          add_zero, zero_mul] <;>
        split_ifs <;>
        (try (simp (config := { decide := true }) only [false_and, and_false, true_and]
          at *; done)) <;>
        field_simp <;> ring
  · rw [if_neg hpath]
    by_cases hoff : (emb c v).balls = 0 ∨ shakePath (emb c v).factor = false
    · have : ∀ d : Draws,
          contInd idx next c .ball o v' (ballTurn chansey maxHP (emb c v) d) = 0 := by
        intro d
        rcases ballTurn_off_cases hHP _ hoff d with h | h <;> rw [h] <;> rfl
      simp [this]
    · -- one ball left on the shake path: the encounter ends
      simp only [not_or, emb_balls, emb_factor, Bool.not_eq_false] at hoff
      obtain ⟨hb, hp⟩ := hoff
      have h2 : ¬ 2 ≤ c.n := fun h => hpath ⟨h, hp⟩
      have hn1 : c.n = 1 := by omega
      have hb' : (emb c v).balls ≠ 0 := by rw [emb_balls]; omega
      have hp' : shakePath (emb c v).factor = true := by rw [emb_factor]; exact hp
      rw [sum_ballTurn_path hHP _ hb' hp']
      simp [ballPhi_contInd, emb_balls, hn1]

theorem range5 : List.range 5 = [0, 1, 2, 3, 4] := rfl

/-- Sum of a function of the flee draw and the roll over all draw vectors. -/
theorem sum_flee_roll (s : SafariState) (H : ℕ → ℚ) :
    ∑ d : Draws, (if fleeCheck s d.1.val = true then (0:ℚ) else H (d.2.1.val % 5)) =
      ((65536 - fleeCnt s : ℕ) : ℚ) * (65536 ^ 3 *
        (13108 * H 0 + 13107 * H 1 + 13107 * H 2 + 13107 * H 3 + 13107 * H 4)) := by
  rw [Fintype.sum_prod_type]
  have inner : ∀ x : Fin 65536,
      ∑ y : Fin 65536 × Fin 65536 × Fin 65536 × Fin 65536,
        (if fleeCheck s (x, y).1.val = true then (0:ℚ) else H ((x, y).2.1.val % 5)) =
      if fleeCheck s x.val = true then 0 else 65536 ^ 3 *
        (13108 * H 0 + 13107 * H 1 + 13107 * H 2 + 13107 * H 3 + 13107 * H 4) := by
    intro x
    split_ifs with hf
    · simp
    · simp only [Bool.false_eq_true, if_false, Fintype.sum_prod_type, sum_fin_const]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, roll_sum]; ring
  simp_rw [inner]
  exact sum_flee_ite s _

/-- Indicator that a bait roll `m` produces observation `o` and value `v'`. -/
def baitInd (c : Ctx) (v : Fin 6) (o : Obs) (v' : Fin 6) (m : ℕ) : ℚ :=
  if (⟨.bait, none, (baitSucc c v m).2⟩ : Obs) = o ∧
    idx (next c .bait o) (baitSucc c v m).1 = v' then 1 else 0

/-- Indicator that a rock roll `m` produces observation `o` and value `v'`. -/
def rockInd (c : Ctx) (v : Fin 6) (o : Obs) (v' : Fin 6) (m : ℕ) : ℚ :=
  if (⟨.rock, none, (rockSucc c v m).2⟩ : Obs) = o ∧
    idx (next c .rock o) (rockSucc c v m).1 = v' then 1 else 0

theorem kern_bait {maxHP : ℕ} (c : Ctx) (v : Fin 6) (o : Obs) (v' : Fin 6) :
    kern (specTurn chansey maxHP) emb idx next c v .bait o v' = kernF c v .bait o v' := by
  simp only [kern, specTurn, kernF]
  have hpt : ∀ d : Draws, contInd idx next c .bait o v' (baitTurn chansey (emb c v) d) =
      if fleeCheck (emb c v) d.1.val = true then 0 else baitInd c v o v' (d.2.1.val % 5) := by
    intro d
    unfold baitTurn
    split_ifs
    · rfl
    · simp only [contInd, baitInd, baitSucc, ← throwBait_mod]
  simp_rw [hpt]
  rw [sum_flee_roll, range5]
  simp (config := { decide := true }) only [surv, rollP, baitInd, List.foldr_cons,
    List.foldr_nil, if_true, if_false]
  split_ifs <;> field_simp <;> ring

theorem kern_rock {maxHP : ℕ} (c : Ctx) (v : Fin 6) (o : Obs) (v' : Fin 6) :
    kern (specTurn chansey maxHP) emb idx next c v .rock o v' = kernF c v .rock o v' := by
  simp only [kern, specTurn, kernF]
  have hpt : ∀ d : Draws, contInd idx next c .rock o v' (rockTurn chansey (emb c v) d) =
      if fleeCheck (emb c v) d.1.val = true then 0 else rockInd c v o v' (d.2.1.val % 5) := by
    intro d
    unfold rockTurn
    split_ifs
    · rfl
    · simp only [contInd, rockInd, rockSucc, ← throwRock_mod]
  simp_rw [hpt]
  rw [sum_flee_roll, range5]
  simp (config := { decide := true }) only [surv, rollP, rockInd, List.foldr_cons,
    List.foldr_nil, if_true, if_false]
  split_ifs <;> field_simp <;> ring

theorem kern_run {maxHP : ℕ} (c : Ctx) (v : Fin 6) (o : Obs) (v' : Fin 6) :
    kern (specTurn chansey maxHP) emb idx next c v .run o v' = kernF c v .run o v' := by
  simp [kern, specTurn, kernF, contInd]

/-- **The closed-form kernel is the draw-counting kernel.** -/
theorem kern_eq {maxHP : ℕ} (hHP : 1 ≤ maxHP) (c : Ctx) (v : Fin 6) (a : Act) (o : Obs)
    (v' : Fin 6) :
    kern (specTurn chansey maxHP) emb idx next c v a o v' = kernF c v a o v' := by
  cases a
  · exact kern_ball hHP c v o v'
  · exact kern_bait c v o v'
  · exact kern_rock c v o v'
  · exact kern_run c v o v'

end Safari
