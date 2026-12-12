import Safari.Bound.Kernel
import SafariCompute.Cert

/-!
# Soundness of the certificate checker

If `checkCert N T M V bound = true`, the value function defined by the
certificate satisfies the hypotheses of `J_le`, so `bound` is an upper bound on
the capture probability of every observable strategy in a fresh `N`-ball
Chansey encounter.
-/

namespace Safari

open BigOperators Finset

/-! ### Scope -/

theorem factorSet_bait : ∀ F ∈ factorSet, baitFactor F ∈ factorSet := by decide
theorem factorSet_rock : ∀ F ∈ factorSet, rockFactor F ∈ factorSet := by decide
theorem factorSet_F0 : chanseyF0 ∈ factorSet := by decide

theorem inScope_iff (N : ℕ) (c : Ctx) : inScope N c = true ↔ c.n ≤ N ∧ c.F ∈ factorSet := by
  simp [inScope]

theorem inScope_next {N : ℕ} {c : Ctx} (a : Act) (o : Obs) (hc : inScope N c = true) :
    inScope N (next c a o) = true := by
  rw [inScope_iff] at hc ⊢
  obtain ⟨hn, hF⟩ := hc
  refine ⟨?_, ?_⟩
  · simp only [next]; split_ifs <;> omega
  · simp only [next]
    cases a <;> simp only [] <;> (try split_ifs) <;>
      first
      | exact hF
      | exact factorSet_F0
      | exact factorSet_bait _ hF
      | exact factorSet_rock _ hF

/-! ### Lists of six weights versus functions on `Fin 6` -/

theorem fins6_map_sum (f : Fin 6 → ℚ) : (fins6.map f).sum = ∑ v, f v := by
  rw [Fin.sum_univ_six]; simp [fins6, ← List.ofFn_eq_map]; ring

theorem belAt_ofFn (w : Fin 6 → ℚ) (v : Fin 6) : belAt (List.ofFn w) v = w v := by
  fin_cases v <;> rfl

theorem sum_ofFn6 (w : Fin 6 → ℚ) : (List.ofFn w).sum = ∑ v, w v := List.sum_ofFn

theorem normL_ofFn (w : Fin 6 → ℚ) :
    normL (List.ofFn w) = List.ofFn (fun v => w v / ∑ u, w u) := by
  simp only [normL, sum_ofFn6, List.map_ofFn]
  rfl

theorem ofFn_smul (l : ℚ) (w : Fin 6 → ℚ) :
    List.ofFn (fun v => l * w v) = (List.ofFn w).map (l * ·) := by
  simp only [List.map_ofFn]; rfl

/-! ### Homogeneity of `Uval` -/

theorem Uval_ofFn_smul (M : Memo) (V : VTab) (c : Ctx) (w : Fin 6 → ℚ) (l : ℚ) (hl : 0 ≤ l) :
    Uval M V c (List.ofFn (fun v => l * w v)) = l * Uval M V c (List.ofFn w) := by
  simp only [Uval, sum_ofFn6, normL_ofFn]
  rw [← Finset.mul_sum]
  rcases hl.lt_or_eq with hl | rfl
  · by_cases ht : ∑ u, w u = 0
    · simp [ht]
    · have hlt : l * ∑ u, w u ≠ 0 := mul_ne_zero hl.ne' ht
      rw [if_neg hlt, if_neg ht]
      have : (fun v => l * w v / (l * ∑ u, w u)) = (fun v => w v / ∑ u, w u) := by
        funext v; field_simp
      rw [this]; ring
  · simp

theorem Uval_ofFn_zero (M : Memo) (V : VTab) (c : Ctx) :
    Uval M V c (List.ofFn (fun _ : Fin 6 => (0 : ℚ))) = 0 := by
  simp [Uval, sum_ofFn6]

/-! ### Unpacking the checker -/

theorem mem_allCtx {N : ℕ} {c : Ctx} (hc : inScope N c = true) : c ∈ allCtx N := by
  rw [inScope_iff] at hc
  obtain ⟨n, F, k⟩ := c
  simp only at hc
  simp only [allCtx, ctxsAt, List.mem_flatMap, List.mem_range]
  exact ⟨n, by omega, F, hc.2, by cases k <;> simp⟩

theorem check_parts {N : ℕ} {T : KTab} {M : Memo} {V : VTab} {bound : ℚ}
    (h : checkCert N T M V bound = true) :
    checkKern N T = true ∧ checkFull N kernF V = true ∧
    (∀ e ∈ M.toList, checkEntry N (kernT T) (kernQT T) M V e.1.1 e.1.2 e.2 = true) ∧
    ∃ x, M.get? (⟨N, chanseyF0, .bt⟩, rootBel) = some x ∧ x ≤ bound := by
  simp only [checkCert, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hk, hf⟩, he⟩, hr⟩ := h
  refine ⟨hk, hf, he, ?_⟩
  split at hr
  · rename_i x hx; exact ⟨x, hx, by simpa using hr⟩
  · simp at hr

theorem kernT_eq {N : ℕ} {T : KTab} (hk : checkKern N T = true) {c : Ctx}
    (hc : inScope N c = true) {a : Act} (ha : a = .bait ∨ a = .rock) {o : Obs}
    (ho : o ∈ relObs a) (v v' : Fin 6) : kernT T c v a o v' = kernF c v a o v' := by
  simp only [checkKern, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk
  have := (hk c (mem_allCtx hc)).1 a (by rcases ha with rfl | rfl <;> simp) o ho v
    (by simp [fins6]) v' (by simp [fins6])
  exact this

theorem kernQT_eq {N : ℕ} {T : KTab} (hk : checkKern N T = true) {c : Ctx}
    (hc : inScope N c = true) (m : Msg) (v v' : Fin 6) : kernQT T c v m v' = kernQ c v m v' := by
  simp only [checkKern, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk
  exact (hk c (mem_allCtx hc)).2 m (by cases m <;> simp [allMsg]) v (by simp [fins6]) v'
    (by simp [fins6])

theorem checkFull_at {N : ℕ} {V : VTab} (hf : checkFull N kernF V = true) {c : Ctx}
    (hc : inScope N c = true) (v : Fin 6) :
    0 ≤ vfL V c v ∧ ∀ a, qFull kernF V c v a ≤ vfL V c v := by
  simp only [checkFull, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨h0, ha⟩ := hf c (mem_allCtx hc) v (by simp [fins6])
  exact ⟨h0, fun a => ha a (by cases a <;> simp [allActs])⟩

theorem entry_facts {N : ℕ} {T : KTab} {M : Memo} {V : VTab} {c : Ctx} {β : Bel} {x : ℚ}
    (he : checkEntry N (kernT T) (kernQT T) M V c β x = true) :
    inScope N c = true ∧ 0 ≤ x ∧ x ≤ ubL V c β ∧
      ∀ a, backup (kernT T) (kernQT T) M V c a β ≤ x := by
  simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at he
  obtain ⟨⟨⟨⟨⟨⟨hs, -⟩, -⟩, -⟩, h0⟩, hub⟩, hb⟩ := he
  exact ⟨hs, h0, hub, fun a => hb a (by cases a <;> simp [allActs])⟩

theorem memo_entry {N : ℕ} {T : KTab} {M : Memo} {V : VTab}
    (he : ∀ e ∈ M.toList, checkEntry N (kernT T) (kernQT T) M V e.1.1 e.1.2 e.2 = true)
    {c : Ctx} {β : Bel} {x : ℚ} (hx : M.get? (c, β) = some x) :
    checkEntry N (kernT T) (kernQT T) M V c β x = true := by
  have hm : ((c, β), x) ∈ M.toList :=
    Std.HashMap.mem_toList_iff_getElem?_eq_some.2 (by rw [← Std.HashMap.get?_eq_getElem?]; exact hx)
  exact he ((c, β), x) hm

/-! ### The certificate's value function and the bridge to the checker -/

/-- The certificate's value function on contexts and weight functions. -/
def Ucert (M : Memo) (V : VTab) (c : Ctx) (w : Fin 6 → ℚ) : ℚ := Uval M V c (List.ofFn w)

theorem Ucert_smul (M : Memo) (V : VTab) (c : Ctx) (w : Fin 6 → ℚ) (l : ℚ) (hl : 0 ≤ l) :
    Ucert M V c (fun v => l * w v) = l * Ucert M V c w := Uval_ofFn_smul M V c w l hl

theorem Ucert_zero (M : Memo) (V : VTab) (c : Ctx) : Ucert M V c (fun _ => 0) = 0 :=
  Uval_ofFn_zero M V c

theorem sum_mul_ite (k w : ℚ) : (if k = 0 then 0 else w * k) = w * k := by
  split_ifs with h <;> simp [h]

theorem postL_ofFn (K : Kern) (c : Ctx) (a : Act) (o : Obs) (w : Fin 6 → ℚ) :
    postL K c a o (List.ofFn w) = List.ofFn (fun v' => ∑ v, w v * K c v a o v') := by
  simp only [postL, belAt_ofFn, sum_mul_ite, fins6, ← List.ofFn_eq_map, List.sum_ofFn]

theorem postQ_ofFn (KQ : KernQ) (c : Ctx) (m : Msg) (w : Fin 6 → ℚ) :
    postQ KQ c m (List.ofFn w) = List.ofFn (fun v' => ∑ v, w v * KQ c v m v') := by
  simp only [postQ, belAt_ofFn, sum_mul_ite, fins6, ← List.ofFn_eq_map, List.sum_ofFn]

theorem rwL_ofFn (c : Ctx) (a : Act) (w : Fin 6 → ℚ) :
    rwL c a (List.ofFn w) = ∑ v, w v * rewF c v a := by
  simp only [rwL, belAt_ofFn, fins6_map_sum]

section Bridge
variable {maxHP : ℕ} (hHP : 1 ≤ maxHP)
include hHP

theorem Rw_eq (c : Ctx) (a : Act) (w : Fin 6 → ℚ) :
    Rw (specTurn chansey maxHP) emb c a w = ∑ v, w v * rewF c v a := by
  simp only [Rw, rew_eq hHP]

theorem post_eq (c : Ctx) (a : Act) (o : Obs) (w : Fin 6 → ℚ) :
    post (specTurn chansey maxHP) emb idx next c a o w = fun v' => ∑ v, w v * kernF c v a o v' := by
  funext v'; simp only [post, kern_eq hHP]

end Bridge

/-! ### Finite sums over actions, messages and observations -/

theorem univ_act : (Finset.univ : Finset Act) = {.ball, .bait, .rock, .run} := by decide
theorem univ_msg : (Finset.univ : Finset Msg) = {.watching, .eating, .angry} := by decide

theorem sum_act (g : Act → ℚ) : ∑ a, g a = g .ball + g .bait + g .rock + g .run := by
  rw [univ_act, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]; ring

theorem sum_msg (g : Msg → ℚ) : ∑ m, g m = g .watching + g .eating + g .angry := by
  rw [univ_msg, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]; ring

theorem allMsg_sum (g : Msg → ℚ) : (allMsg.map g).sum = ∑ m, g m := by
  simp [allMsg, sum_msg]; ring

def obsEquiv : Act × Option (Fin 4) × Msg ≃ Obs :=
  ⟨fun p => ⟨p.1, p.2.1, p.2.2⟩, fun o => (o.act, o.shakes, o.msg), fun _ => rfl, fun _ => rfl⟩

theorem sum_obs (g : Obs → ℚ) :
    ∑ o, g o = ∑ a : Act, ∑ sh : Option (Fin 4), ∑ m : Msg, g ⟨a, sh, m⟩ := by
  rw [← Fintype.sum_equiv obsEquiv (fun p => g (obsEquiv p)) g (fun _ => rfl)]
  simp only [Fintype.sum_prod_type]; rfl

theorem sum_pShake (b : ℕ) (hb : b ≤ 65536) :
    ∑ j : Fin 4, pShake b j.val = 1 - pCatch b := by
  simp only [Fin.sum_univ_four, pShake, pCatch, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  push_cast [Nat.cast_sub hb]
  field_simp
  ring

theorem pShake_nonneg (b j : ℕ) : 0 ≤ pShake b j := by unfold pShake; positivity

/-! ### Shape of the closed-form kernel -/

theorem next_ball_shakes (c : Ctx) (act : Act) (sh : Option (Fin 4)) (m : Msg) :
    next c .ball ⟨act, sh, m⟩ = next c .ball ⟨.ball, some 0, m⟩ := by
  simp [next]

theorem kernF_ball_shape (c : Ctx) (v : Fin 6) (act : Act) (sh : Option (Fin 4)) (m : Msg)
    (v' : Fin 6) :
    kernF c v .ball ⟨act, sh, m⟩ v' =
      if act = .ball then
        (match sh with
         | some j => pShake (thr c.F) j.val * kernQ c v m v'
         | none => 0)
      else 0 := by
  unfold kernF kernQ
  rw [next_ball_shakes c act sh m]
  cases sh with
  | none => split_ifs <;> simp
  | some j =>
    by_cases hp : 2 ≤ c.n ∧ shakePath c.F = true
    · simp only [hp, and_self, if_true, Obs.mk.injEq, true_and]
      rcases act <;> simp [hp] <;> split_ifs <;> simp_all
    · simp only [hp, if_false]
      split_ifs <;> simp_all

theorem kernF_bait_zero (c : Ctx) (v : Fin 6) (act : Act) (sh : Option (Fin 4)) (m : Msg)
    (v' : Fin 6) (h : ¬ (act = .bait ∧ sh = none)) : kernF c v .bait ⟨act, sh, m⟩ v' = 0 := by
  have hn : ∀ (C D : Prop), ¬ ((Act.bait = act ∧ none = sh ∧ C) ∧ D) :=
    fun C D h' => h ⟨h'.1.1.symm, h'.1.2.1.symm⟩
  simp only [kernF, range5, List.foldr_cons, List.foldr_nil, Obs.mk.injEq, hn, if_false,
    add_zero, mul_zero]

theorem kernF_rock_zero (c : Ctx) (v : Fin 6) (act : Act) (sh : Option (Fin 4)) (m : Msg)
    (v' : Fin 6) (h : ¬ (act = .rock ∧ sh = none)) : kernF c v .rock ⟨act, sh, m⟩ v' = 0 := by
  have hn : ∀ (C D : Prop), ¬ ((Act.rock = act ∧ none = sh ∧ C) ∧ D) :=
    fun C D h' => h ⟨h'.1.1.symm, h'.1.2.1.symm⟩
  simp only [kernF, range5, List.foldr_cons, List.foldr_nil, Obs.mk.injEq, hn, if_false,
    add_zero, mul_zero]

theorem relObs_nodup (a : Act) : (relObs a).Nodup := by cases a <;> decide

theorem mem_relObs_ball (j : Fin 4) (m : Msg) : (⟨.ball, some j, m⟩ : Obs) ∈ relObs .ball := by
  fin_cases j <;> cases m <;> decide

theorem kernF_off (c : Ctx) (v : Fin 6) (a : Act) (o : Obs) (v' : Fin 6) (ho : o ∉ relObs a) :
    kernF c v a o v' = 0 := by
  obtain ⟨act, sh, m⟩ := o
  cases a with
  | ball =>
    rw [kernF_ball_shape]
    split_ifs with h
    · subst h
      cases sh with
      | none => rfl
      | some j => exact absurd (mem_relObs_ball j m) ho
    · rfl
  | bait =>
    apply kernF_bait_zero
    rintro ⟨rfl, rfl⟩; exact ho (by cases m <;> decide)
  | rock =>
    apply kernF_rock_zero
    rintro ⟨rfl, rfl⟩; exact ho (by cases m <;> decide)
  | run => rfl

theorem sum_obs_rel (a : Act) (G : Obs → ℚ) (hG : ∀ o, o ∉ relObs a → G o = 0) :
    ∑ o, G o = ((relObs a).map G).sum := by
  rw [← List.sum_toFinset G (relObs_nodup a)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro o _ ho
  exact hG o (by simpa using ho)

/-! ### Bounds on the certificate's value function -/

section Bounds
variable {N : ℕ} {T : KTab} {M : Memo} {V : VTab}
  (he : ∀ e ∈ M.toList, checkEntry N (kernT T) (kernQT T) M V e.1.1 e.1.2 e.2 = true)
  (hf : checkFull N kernF V = true)
include he hf

theorem Uhat_bounds {c : Ctx} (hc : inScope N c = true) (β : Fin 6 → ℚ) (hβ : ∀ v, 0 ≤ β v) :
    0 ≤ Uhat M V c (List.ofFn β) ∧ Uhat M V c (List.ofFn β) ≤ ubL V c (List.ofFn β) := by
  unfold Uhat
  split
  · rename_i x hx
    obtain ⟨-, h0, hub, -⟩ := entry_facts (memo_entry he hx)
    exact ⟨h0, hub⟩
  · refine ⟨?_, le_refl _⟩
    simp only [ubL, belAt_ofFn, fins6_map_sum]
    exact Finset.sum_nonneg fun v _ => mul_nonneg (hβ v) (checkFull_at hf hc v).1

theorem Ucert_bounds {c : Ctx} (hc : inScope N c = true) (p : Fin 6 → ℚ) (hp : ∀ v, 0 ≤ p v) :
    0 ≤ Ucert M V c p ∧ Ucert M V c p ≤ ∑ v, p v * vfL V c v := by
  simp only [Ucert, Uval, sum_ofFn6, normL_ofFn]
  by_cases ht : ∑ u, p u = 0
  · have hz : ∀ v, p v = 0 := fun v =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hp u)).1 ht v (Finset.mem_univ _)
    simp [ht, hz]
  · rw [if_neg ht]
    have tpos : 0 < ∑ u, p u :=
      lt_of_le_of_ne (Finset.sum_nonneg fun u _ => hp u) (Ne.symm ht)
    have hβ : ∀ v, 0 ≤ p v / ∑ u, p u := fun v => div_nonneg (hp v) tpos.le
    obtain ⟨h0, hub⟩ := Uhat_bounds he hf hc _ hβ
    refine ⟨mul_nonneg tpos.le h0, ?_⟩
    calc (∑ u, p u) * Uhat M V c (List.ofFn fun v => p v / ∑ u, p u)
        ≤ (∑ u, p u) * ubL V c (List.ofFn fun v => p v / ∑ u, p u) :=
          mul_le_mul_of_nonneg_left hub tpos.le
      _ = ∑ v, p v * vfL V c v := by
          simp only [ubL, belAt_ofFn, fins6_map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          field_simp

end Bounds

/-! ### The Bellman inequality for the certificate -/

/-- Left-hand side of the Bellman inequality of `J_le` for the certificate. -/
def lhs (maxHP : ℕ) (M : Memo) (V : VTab) (c : Ctx) (a : Act) (w : Fin 6 → ℚ) : ℚ :=
  Rw (specTurn chansey maxHP) emb c a w +
    ∑ o, Ucert M V (next c a o) (post (specTurn chansey maxHP) emb idx next c a o w)

theorem fun_mul_sum (l : ℚ) (w : Fin 6 → ℚ) (k : Fin 6 → Fin 6 → ℚ) :
    (fun v' => ∑ v, w v * (l * k v v')) = (fun v' => l * ∑ v, w v * k v v') := by
  funext v'; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_; ring

theorem fun_sum_zero (w : Fin 6 → ℚ) :
    (fun _ : Fin 6 => ∑ v : Fin 6, w v * (0 : ℚ)) = (fun _ => 0) := by
  funext; simp

section Main
variable {N : ℕ} {T : KTab} {M : Memo} {V : VTab} {maxHP : ℕ}

theorem lhs_eq_backup (hHP : 1 ≤ maxHP) (hk : checkKern N T = true) {c : Ctx}
    (hc : inScope N c = true) (a : Act) (w : Fin 6 → ℚ) :
    lhs maxHP M V c a w = backup (kernT T) (kernQT T) M V c a (List.ofFn w) := by
  unfold lhs
  rw [Rw_eq hHP]
  simp_rw [post_eq hHP]
  cases a with
  | ball =>
    simp only [backup, rwL_ofFn]
    congr 1
    rw [sum_obs, sum_act]
    have hz : ∀ act, act ≠ .ball → ∀ sh m,
        Ucert M V (next c .ball ⟨act, sh, m⟩)
          (fun v' => ∑ v, w v * kernF c v .ball ⟨act, sh, m⟩ v') = 0 := by
      intro act hact sh m
      simp only [kernF_ball_shape, if_neg hact, fun_sum_zero]
      exact Ucert_zero M V _
    simp only [hz .bait (by decide), hz .rock (by decide), hz .run (by decide),
      Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_option]
    simp only [kernF_ball_shape, if_true, fun_sum_zero, Ucert_zero, Finset.sum_const_zero,
      zero_add, fun_mul_sum]
    simp only [Ucert_smul M V _ _ _ (pShake_nonneg _ _), next_ball_shakes]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    simp only [postQ_ofFn, kernQT_eq hk hc, allMsg_sum]
    by_cases hp : 2 ≤ c.n ∧ shakePath c.F = true
    · rw [sum_pShake _ (thr_le _ hp.2)]; rfl
    · have hq : ∀ m v v', kernQ c v m v' = 0 := by
        intro m v v'; unfold kernQ; rw [if_neg]; tauto
      simp only [hq, fun_sum_zero]
      have : ∀ m : Msg, Ucert M V (next c .ball ⟨.ball, some 0, m⟩) (fun _ => 0) = 0 :=
        fun m => Ucert_zero M V _
      simp only [Ucert] at this
      simp only [List.ofFn_const, Ucert] at *
      simp only [this, Finset.sum_const_zero, mul_zero]
  | bait =>
    simp only [backup, rwL_ofFn]
    congr 1
    rw [sum_obs_rel .bait _ (fun o ho => by
      simp only [kernF_off c _ .bait o _ ho, fun_sum_zero]; exact Ucert_zero M V _)]
    refine congrArg List.sum (List.map_congr_left fun o ho => ?_)
    simp only [postL_ofFn, Ucert, kernT_eq hk hc (Or.inl rfl) ho]
  | rock =>
    simp only [backup, rwL_ofFn]
    congr 1
    rw [sum_obs_rel .rock _ (fun o ho => by
      simp only [kernF_off c _ .rock o _ ho, fun_sum_zero]; exact Ucert_zero M V _)]
    refine congrArg List.sum (List.map_congr_left fun o ho => ?_)
    simp only [postL_ofFn, Ucert, kernT_eq hk hc (Or.inr rfl) ho]
  | run =>
    simp only [backup]
    have h1 : ∀ v, rewF c v .run = 0 := fun v => rfl
    have h2 : ∀ v o v', kernF c v .run o v' = 0 := fun v o v' => rfl
    simp only [h1, h2, mul_zero, Finset.sum_const_zero, fun_sum_zero, Ucert_zero, zero_add]

theorem lhs_smul (hHP : 1 ≤ maxHP) (c : Ctx) (a : Act) (w : Fin 6 → ℚ) (l : ℚ) (hl : 0 ≤ l) :
    lhs maxHP M V c a (fun v => l * w v) = l * lhs maxHP M V c a w := by
  unfold lhs
  rw [Rw_eq hHP, Rw_eq hHP]
  simp_rw [post_eq hHP]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun v _ => ?_; ring
  · refine Finset.sum_congr rfl fun o _ => ?_
    rw [← Ucert_smul M V _ _ l hl]
    congr 1; funext v'; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_; ring

end Main

section Final
variable {N : ℕ} {T : KTab} {M : Memo} {V : VTab} {maxHP : ℕ}

/-- `lhs` against the full-information bound (used when the belief is not in the
certificate). -/
theorem lhs_le_ub (hHP : 1 ≤ maxHP)
    (he : ∀ e ∈ M.toList, checkEntry N (kernT T) (kernQT T) M V e.1.1 e.1.2 e.2 = true)
    (hf : checkFull N kernF V = true) {c : Ctx} (hc : inScope N c = true) (a : Act)
    (β : Fin 6 → ℚ) (hβ : ∀ v, 0 ≤ β v) :
    lhs maxHP M V c a β ≤ ∑ v, β v * vfL V c v := by
  unfold lhs
  rw [Rw_eq hHP]
  simp_rw [post_eq hHP]
  have hpost : ∀ o v', 0 ≤ ∑ v, β v * kernF c v a o v' := by
    intro o v'
    refine Finset.sum_nonneg fun v _ => mul_nonneg (hβ v) ?_
    rw [← kern_eq hHP]; exact kern_nonneg _ _ _ _ _ _ _ _ _
  calc ∑ v, β v * rewF c v a + ∑ o, Ucert M V (next c a o) (fun v' => ∑ v, β v * kernF c v a o v')
      ≤ ∑ v, β v * rewF c v a +
          ∑ o, ∑ v', (∑ v, β v * kernF c v a o v') * vfL V (next c a o) v' := by
        gcongr with o _
        exact (Ucert_bounds he hf (inScope_next a o hc) _ (hpost o)).2
    _ = ∑ v, β v * (rewF c v a +
          ∑ o, ∑ v', kernF c v a o v' * vfL V (next c a o) v') := by
        have e1 : ∀ o : Obs, ∑ v', (∑ v, β v * kernF c v a o v') * vfL V (next c a o) v' =
            ∑ v, ∑ v', β v * (kernF c v a o v' * vfL V (next c a o) v') := by
          intro o
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => ?_
          ring
        simp only [e1, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_comm
    _ ≤ ∑ v, β v * vfL V c v := by
        gcongr with v _
        · exact hβ v
        have hq := (checkFull_at hf hc v).2 a
        unfold qFull at hq
        rw [sum_obs_rel a (fun o => ∑ v', kernF c v a o v' * vfL V (next c a o) v')
          (fun o ho => by simp [kernF_off c v a o _ ho])]
        simpa [fins6_map_sum] using hq

/-- **Bellman inequality for the certificate.** -/
theorem bellman (hHP : 1 ≤ maxHP) (hk : checkKern N T = true)
    (he : ∀ e ∈ M.toList, checkEntry N (kernT T) (kernQT T) M V e.1.1 e.1.2 e.2 = true)
    (hf : checkFull N kernF V = true) {c : Ctx} (hc : inScope N c = true) (w : Fin 6 → ℚ)
    (hw : ∀ v, 0 ≤ w v) (a : Act) :
    lhs maxHP M V c a w ≤ Ucert M V c w := by
  by_cases ht : ∑ u, w u = 0
  · have hz : ∀ v, w v = 0 := fun v =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hw u)).1 ht v (Finset.mem_univ _)
    have hw0 : w = fun v => 0 * w v := by funext v; simp [hz v]
    rw [hw0, lhs_smul hHP c a w 0 le_rfl, zero_mul]
    exact (Ucert_bounds he hf hc _ (fun v => by simp)).1
  · have tpos : 0 < ∑ u, w u := lt_of_le_of_ne (Finset.sum_nonneg fun u _ => hw u) (Ne.symm ht)
    set t := ∑ u, w u with ht_def
    set β : Fin 6 → ℚ := fun v => w v / t with hβ_def
    have hβ : ∀ v, 0 ≤ β v := fun v => div_nonneg (hw v) tpos.le
    have hwβ : w = fun v => t * β v := by funext v; simp only [hβ_def]; field_simp
    have hU : Ucert M V c w = t * Uhat M V c (List.ofFn β) := by
      simp only [Ucert, Uval, sum_ofFn6, normL_ofFn, ← ht_def, if_neg ht]
      rfl
    rw [hU, hwβ, lhs_smul hHP c a β t tpos.le]
    apply mul_le_mul_of_nonneg_left _ tpos.le
    rw [lhs_eq_backup hHP hk hc a β]
    unfold Uhat
    split
    · rename_i x hx
      exact (entry_facts (memo_entry he hx)).2.2.2 a
    · rw [← lhs_eq_backup hHP hk hc a β]
      have := lhs_le_ub hHP he hf hc a β hβ
      rw [show ubL V c (List.ofFn β) = ∑ v, β v * vfL V c v by
        simp only [ubL, belAt_ofFn, fins6_map_sum]]
      exact this

theorem ofFn_single : List.ofFn (Pi.single (0 : Fin 6) (1 : ℚ)) = rootBel := by
  simp [rootBel, List.ofFn_succ, Pi.single_apply]

theorem normL_rootBel : normL rootBel = rootBel := by
  simp [normL, rootBel]

/-- **Soundness of the certificate check.** -/
theorem upper_of_check (hHP : 1 ≤ maxHP) {bound : ℚ} (h : checkCert N T M V bound = true)
    (σ : Strategy) (Tn : ℕ) :
    capW (specTurn chansey maxHP) σ Tn [] (initState chansey N) ≤ bound := by
  obtain ⟨hk, hf, he, x, hx, hxb⟩ := check_parts h
  have hroot : initState chansey N = emb ⟨N, chanseyF0, .bt⟩ 0 := rfl
  have hsc : inScope N ⟨N, chanseyF0, .bt⟩ = true := by
    rw [inScope_iff]; exact ⟨le_rfl, factorSet_F0⟩
  rw [hroot, ← J_single]
  have hJ := J_le (specTurn chansey maxHP) emb idx next (closed_spec maxHP) (Ucert M V)
    (fun c => inScope N c = true) (fun c a o hc => inScope_next a o hc)
    (fun c w hc hw => (Ucert_bounds he hf hc w hw).1)
    (fun c w a hc hw => bellman hHP hk he hf hc w hw a) σ Tn [] ⟨N, chanseyF0, .bt⟩
    (Pi.single 0 1) hsc (fun v => by rw [Pi.single_apply]; split_ifs <;> norm_num)
  refine le_trans hJ (le_of_eq_of_le ?_ hxb)
  simp only [Ucert, Uval, ofFn_single]
  have hs : rootBel.sum = 1 := by simp [rootBel]
  rw [hs, if_neg one_ne_zero, one_mul, normL_rootBel]
  unfold Uhat
  rw [hx]

end Final

end Safari
