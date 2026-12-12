import Safari.Bound.Linear
import Safari.Statement.Random

/-!
# Bellman-inequality bounds for randomized strategies

The argument of `Safari.Bound.Linear` for a strategy that randomizes its
action.  Its one-step recursion (`JR_succ`) averages the recursion of
`J_succ` over the four actions with the strategy's probabilities.  Since each
action's backup is at most `U`, so is their average, and `JR_le` follows by
the same induction over turns as `J_le`, with the same hypotheses.
-/

namespace Safari

open BigOperators Finset

section GenericR

variable {S C V : Type} [Fintype V] [DecidableEq V]
variable (turn : S → Act → Draws → Step S) (emb : C → V → S)
  (idx : C → S → V) (next : C → Act → Obs → C)

/-- Pointwise decomposition of a one-turn outcome, with real values. -/
theorem stepValR_decomp (hC : Closed turn emb idx next) (c : C) (v : V) (a : Act)
    (d : Draws) (k : Obs → S → ℝ) :
    stepValR k (turn (emb c v) a d) =
      ((stepVal (fun _ _ => 0) (turn (emb c v) a d) : ℚ) : ℝ) +
        ∑ o, ∑ v', ((contInd idx next c a o v' (turn (emb c v) a d) : ℚ) : ℝ) *
          k o (emb (next c a o) v') := by
  rcases hx : turn (emb c v) a d with _ | _ | _ | ⟨o₀, s₀⟩ <;>
    simp only [stepValR, stepVal, contInd, Rat.cast_zero, Rat.cast_one, zero_mul,
      Finset.sum_const_zero, add_zero]
  rw [zero_add, Finset.sum_eq_single o₀, Finset.sum_eq_single (idx (next c a o₀) s₀)]
  · simp [hC c v a d o₀ s₀ hx]
  · intro v' _ hv'; simp [Ne.symm hv']
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro o _ ho; simp [Ne.symm ho]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- One action's average over the draws, from one hidden state: the immediate
capture probability plus the continuations, weighted by the kernel. -/
theorem avgR_emb (hC : Closed turn emb idx next) (c : C) (v : V) (a : Act)
    (k : Obs → S → ℝ) :
    turnAvgR turn k (emb c v) a =
      (rew turn (emb c v) a : ℝ) +
        ∑ o, ∑ v', (kern turn emb idx next c v a o v' : ℝ) * k o (emb (next c a o) v') := by
  simp only [turnAvgR, rew, kern]
  simp_rw [stepValR_decomp turn emb idx next hC c v a _ k]
  simp only [Rat.cast_div, Rat.cast_sum, Rat.cast_pow, Rat.cast_ofNat]
  rw [Finset.sum_add_distrib, add_div]
  refine congrArg (HAdd.hAdd _) ?_
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun v' _ => ?_
  rw [← Finset.sum_mul, div_mul_eq_mul_div]

/-- One action's average over the draws, against a distribution `w` over the
hidden values of context `c`: the immediate capture mass plus the
continuations, weighted by the unnormalised posteriors. -/
theorem avgR_decomp (hC : Closed turn emb idx next) (c : C) (a : Act) (w : V → ℚ)
    (k : Obs → S → ℝ) :
    ∑ v, (w v : ℝ) * turnAvgR turn k (emb c v) a =
      (Rw turn emb c a w : ℝ) +
        ∑ o, ∑ v', (post turn emb idx next c a o w v' : ℝ) * k o (emb (next c a o) v') := by
  simp only [avgR_emb turn emb idx next hC, Rw, post, Rat.cast_sum, Rat.cast_mul]
  simp only [mul_add, Finset.sum_add_distrib]
  refine congrArg (HAdd.hAdd _) ?_
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v' _ => ?_
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

/-- Capture probability of a randomized strategy against an unnormalised
distribution `w` over the hidden values of context `c`. -/
noncomputable def JR (σ : RStrategy) (T : ℕ) (h : List Obs) (c : C) (w : V → ℚ) : ℝ :=
  ∑ v, (w v : ℝ) * capR turn σ T h (emb c v)

/-- One action's backup against `JR`. -/
noncomputable def QR (σ : RStrategy) (T : ℕ) (h : List Obs) (c : C) (w : V → ℚ) (a : Act) : ℝ :=
  (Rw turn emb c a w : ℝ) +
    ∑ o, JR turn emb σ T (h ++ [o]) (next c a o) (post turn emb idx next c a o w)

/-- Exact one-step recursion of `JR`: the strategy's average of the four
actions' backups. -/
theorem JR_succ (hC : Closed turn emb idx next) (σ : RStrategy) (T : ℕ) (h : List Obs)
    (c : C) (w : V → ℚ) :
    JR turn emb σ (T + 1) h c w =
      σ.prob h .ball * QR turn emb idx next σ T h c w .ball +
      σ.prob h .bait * QR turn emb idx next σ T h c w .bait +
      σ.prob h .rock * QR turn emb idx next σ T h c w .rock +
      σ.prob h .run * QR turn emb idx next σ T h c w .run := by
  have key : ∀ a, ∑ v, (w v : ℝ) * (σ.prob h a *
      turnAvgR turn (fun o s' => capR turn σ T (h ++ [o]) s') (emb c v) a) =
      σ.prob h a * QR turn emb idx next σ T h c w a := by
    intro a
    simp_rw [mul_left_comm _ (σ.prob h a)]
    rw [← Finset.mul_sum, avgR_decomp turn emb idx next hC c a w]
    rfl
  simp only [JR, capR, mul_add, Finset.sum_add_distrib, key]

/-- **Bellman-inequality bound, randomized strategies.** The hypotheses are
those of `J_le`. -/
theorem JR_le (hC : Closed turn emb idx next) (U : C → (V → ℚ) → ℚ) (P : C → Prop)
    (hP : ∀ c a o, P c → P (next c a o))
    (hU0 : ∀ c w, P c → (∀ v, 0 ≤ w v) → 0 ≤ U c w)
    (hB : ∀ c w a, P c → (∀ v, 0 ≤ w v) →
      Rw turn emb c a w + ∑ o, U (next c a o) (post turn emb idx next c a o w) ≤ U c w)
    (σ : RStrategy) :
    ∀ T h c w, P c → (∀ v, 0 ≤ w v) → JR turn emb σ T h c w ≤ U c w := by
  intro T
  induction T with
  | zero =>
    intro h c w hc hw
    simp only [JR, capR, mul_zero, Finset.sum_const_zero]
    exact_mod_cast hU0 c w hc hw
  | succ T ih =>
    intro h c w hc hw
    have hQ : ∀ a, QR turn emb idx next σ T h c w a ≤ U c w := by
      intro a
      calc QR turn emb idx next σ T h c w a
          ≤ (Rw turn emb c a w : ℝ) +
              ∑ o, (U (next c a o) (post turn emb idx next c a o w) : ℝ) := by
            unfold QR
            gcongr with o _
            exact ih _ _ _ (hP c a o hc) (post_nonneg turn emb idx next c a o w hw)
        _ ≤ U c w := by exact_mod_cast hB c w a hc hw
    rw [JR_succ turn emb idx next hC]
    have hp := σ.prob_nonneg h
    calc _ ≤ σ.prob h .ball * (U c w : ℝ) + σ.prob h .bait * (U c w : ℝ) +
            σ.prob h .rock * (U c w : ℝ) + σ.prob h .run * (U c w : ℝ) := by
          gcongr <;> first | exact hp _ | exact hQ _
      _ = (U c w : ℝ) * (σ.prob h .ball + σ.prob h .bait + σ.prob h .rock +
            σ.prob h .run) := by ring
      _ = U c w := by rw [σ.prob_sum, mul_one]

/-- `JR` against a point mass is `capR`. -/
theorem JR_single (σ : RStrategy) (T : ℕ) (h : List Obs) (c : C) (v₀ : V) :
    JR turn emb σ T h c (Pi.single v₀ 1) = capR turn σ T h (emb c v₀) := by
  rw [JR, Finset.sum_eq_single v₀]
  · simp
  · intro v _ hv; simp [hv]
  · intro h; exact absurd (Finset.mem_univ _) h

end GenericR

end Safari
