import Safari.Statement.Game
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Bellman-inequality upper bounds for observable strategies

Generic theory, for any game `turn : S → Act → Draws → Step S`.

The hidden states of interest are organised in *contexts* `c : C`, each with a
finite set `V` of hidden values (`emb c v` is the hidden state with value `v`
in context `c`, and `idx c s` recovers the value).  The closure hypothesis says
that every continuation from a state of context `c`, after action `a` and
observation `o`, lands in the context `next c a o` — i.e. the observations
determine the context, and only the value `v` is hidden.

`J σ T h c w = ∑ v, w v * capW σ T h (emb c v)` is the capture probability of
`σ` against the unnormalised distribution `w` over hidden values.  Because the
action `σ h` does not depend on `v` (observability), `J` satisfies an exact
one-step recursion (`J_succ`).  Hence any `U ≥ 0` satisfying the Bellman
inequality for every action bounds `J` for every strategy and every horizon
(`J_le`) — including strategies that throw bait or rocks forever.
-/

namespace Safari

open BigOperators Finset

instance : Fintype Act :=
  Fintype.ofList [.ball, .bait, .rock, .run] (by intro a; cases a <;> simp)

instance : Fintype Msg :=
  Fintype.ofList [.watching, .eating, .angry] (by intro a; cases a <;> simp)

instance : Fintype Obs :=
  Fintype.ofEquiv (Act × Option (Fin 4) × Msg)
    ⟨fun p => ⟨p.1, p.2.1, p.2.2⟩, fun o => (o.act, o.shakes, o.msg),
      fun _ => rfl, fun _ => rfl⟩

/-- One-step unfolding of `capW`. -/
theorem capW_succ {S : Type} (turn : S → Act → Draws → Step S) (σ : Strategy) (T : ℕ)
    (h : List Obs) (s : S) :
    capW turn σ (T + 1) h s =
      (∑ d : Draws, stepVal (fun o s' => capW turn σ T (h ++ [o]) s') (turn s (σ h) d)) /
        65536 ^ 5 := rfl

/-- Capture probabilities are non-negative. -/
theorem capW_nonneg {S : Type} (turn : S → Act → Draws → Step S) (σ : Strategy) :
    ∀ T h s, 0 ≤ capW turn σ T h s := by
  intro T
  induction T with
  | zero => intro h s; simp [capW]
  | succ T ih =>
    intro h s
    simp only [capW]
    apply div_nonneg _ (by positivity)
    apply Finset.sum_nonneg
    intro d _
    cases turn s (σ h) d <;> simp [stepVal, ih]

/-- Capture probabilities are non-decreasing in the horizon. -/
theorem capW_mono {S : Type} (turn : S → Act → Draws → Step S) (σ : Strategy) :
    ∀ T h s, capW turn σ T h s ≤ capW turn σ (T + 1) h s := by
  intro T
  induction T with
  | zero => intro h s; simpa [capW] using capW_nonneg turn σ 1 h s
  | succ T ih =>
    intro h s
    rw [capW_succ turn σ (T + 1), capW_succ turn σ T]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro d _
    cases turn s (σ h) d <;> simp only [stepVal, le_refl]
    exact ih _ _

section Generic

variable {S C V : Type} [Fintype V] [DecidableEq V]
variable (turn : S → Act → Draws → Step S) (emb : C → V → S)
  (idx : C → S → V) (next : C → Act → Obs → C)

/-- Probability that one turn from `s` under action `a` ends in a capture (or
in unmodelled behaviour, which is counted as a capture). -/
def rew (s : S) (a : Act) : ℚ :=
  (∑ d : Draws, stepVal (fun _ _ => 0) (turn s a d)) / 65536 ^ 5

/-- Indicator that a turn's outcome is the observation `o` followed by the
hidden value `v'` in context `next c a o`. -/
def contInd (c : C) (a : Act) (o : Obs) (v' : V) : Step S → ℚ
  | .cont o' s' => if o' = o ∧ idx (next c a o) s' = v' then 1 else 0
  | _ => 0

/-- Transition weight from value `v` of context `c` to value `v'` of context
`next c a o`, with observation `o`. -/
def kern (c : C) (v : V) (a : Act) (o : Obs) (v' : V) : ℚ :=
  (∑ d : Draws, contInd idx next c a o v' (turn (emb c v) a d)) / 65536 ^ 5

/-- Closure: continuations land in the context determined by the observation. -/
def Closed : Prop :=
  ∀ c v a d o s', turn (emb c v) a d = .cont o s' →
    emb (next c a o) (idx (next c a o) s') = s'

theorem contInd_nonneg (c : C) (a : Act) (o : Obs) (v' : V) (x : Step S) :
    0 ≤ contInd idx next c a o v' x := by
  cases x <;> simp only [contInd, le_refl] <;> split_ifs <;> norm_num

theorem kern_nonneg (c : C) (v : V) (a : Act) (o : Obs) (v' : V) :
    0 ≤ kern turn emb idx next c v a o v' :=
  div_nonneg (Finset.sum_nonneg fun _ _ => contInd_nonneg idx next _ _ _ _ _) (by positivity)

/-- Pointwise decomposition of a one-turn outcome. -/
theorem stepVal_decomp (hC : Closed turn emb idx next) (c : C) (v : V) (a : Act)
    (d : Draws) (k : Obs → S → ℚ) :
    stepVal k (turn (emb c v) a d) =
      stepVal (fun _ _ => 0) (turn (emb c v) a d) +
        ∑ o, ∑ v', contInd idx next c a o v' (turn (emb c v) a d) *
          k o (emb (next c a o) v') := by
  rcases hx : turn (emb c v) a d with _ | _ | _ | ⟨o₀, s₀⟩ <;>
    simp only [stepVal, contInd, zero_mul, Finset.sum_const_zero, add_zero]
  rw [zero_add, Finset.sum_eq_single o₀, Finset.sum_eq_single (idx (next c a o₀) s₀)]
  · simp [hC c v a d o₀ s₀ hx]
  · intro v' _ hv'; simp [Ne.symm hv']
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro o _ ho; simp [Ne.symm ho]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- One-step recursion of `capW` on states of a context. -/
theorem capW_succ_emb (hC : Closed turn emb idx next) (σ : Strategy) (T : ℕ)
    (h : List Obs) (c : C) (v : V) :
    capW turn σ (T + 1) h (emb c v) =
      rew turn (emb c v) (σ h) +
        ∑ o, ∑ v', kern turn emb idx next c v (σ h) o v' *
          capW turn σ T (h ++ [o]) (emb (next c (σ h) o) v') := by
  simp only [capW, rew, kern]
  simp_rw [stepVal_decomp turn emb idx next hC c v (σ h) _
    (fun o s' => capW turn σ T (h ++ [o]) s')]
  rw [Finset.sum_add_distrib, add_div]
  congr 1
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun v' _ => ?_
  rw [← Finset.sum_mul, div_mul_eq_mul_div]

/-- Capture probability against an unnormalised distribution `w` over the
hidden values of context `c`. -/
def J (σ : Strategy) (T : ℕ) (h : List Obs) (c : C) (w : V → ℚ) : ℚ :=
  ∑ v, w v * capW turn σ T h (emb c v)

/-- Immediate capture mass. -/
def Rw (c : C) (a : Act) (w : V → ℚ) : ℚ :=
  ∑ v, w v * rew turn (emb c v) a

/-- Unnormalised distribution over hidden values after observing `o`. -/
def post (c : C) (a : Act) (o : Obs) (w : V → ℚ) : V → ℚ :=
  fun v' => ∑ v, w v * kern turn emb idx next c v a o v'

theorem post_nonneg (c : C) (a : Act) (o : Obs) (w : V → ℚ) (hw : ∀ v, 0 ≤ w v) (v' : V) :
    0 ≤ post turn emb idx next c a o w v' :=
  Finset.sum_nonneg fun v _ => mul_nonneg (hw v) (kern_nonneg turn emb idx next _ _ _ _ _)

/-- Exact one-step recursion of `J` (uses that `σ h` does not depend on `v`). -/
theorem J_succ (hC : Closed turn emb idx next) (σ : Strategy) (T : ℕ) (h : List Obs)
    (c : C) (w : V → ℚ) :
    J turn emb σ (T + 1) h c w =
      Rw turn emb c (σ h) w +
        ∑ o, J turn emb σ T (h ++ [o]) (next c (σ h) o) (post turn emb idx next c (σ h) o w) := by
  simp only [J, Rw, post]
  simp_rw [capW_succ_emb turn emb idx next hC σ T h c, mul_add, Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v' _ => ?_
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

/-- **Bellman-inequality bound.** If `U` is non-negative and, on a class of
contexts closed under `next`, dominates every action's one-step backup, then
`U` bounds the capture probability of every observable strategy, for every
horizon and history. -/
theorem J_le (hC : Closed turn emb idx next) (U : C → (V → ℚ) → ℚ) (P : C → Prop)
    (hP : ∀ c a o, P c → P (next c a o))
    (hU0 : ∀ c w, P c → (∀ v, 0 ≤ w v) → 0 ≤ U c w)
    (hB : ∀ c w a, P c → (∀ v, 0 ≤ w v) →
      Rw turn emb c a w + ∑ o, U (next c a o) (post turn emb idx next c a o w) ≤ U c w)
    (σ : Strategy) :
    ∀ T h c w, P c → (∀ v, 0 ≤ w v) → J turn emb σ T h c w ≤ U c w := by
  intro T
  induction T with
  | zero => intro h c w hc hw; simpa [J, capW] using hU0 c w hc hw
  | succ T ih =>
    intro h c w hc hw
    rw [J_succ turn emb idx next hC]
    refine le_trans ?_ (hB c w (σ h) hc hw)
    gcongr with o _
    exact ih _ _ _ (hP c _ o hc) (post_nonneg turn emb idx next c _ o w hw)

/-- `J` against a point mass is `capW`. -/
theorem J_single (σ : Strategy) (T : ℕ) (h : List Obs) (c : C) (v₀ : V) :
    J turn emb σ T h c (Pi.single v₀ 1) = capW turn σ T h (emb c v₀) := by
  simp [J, Pi.single_apply]

end Generic

end Safari
