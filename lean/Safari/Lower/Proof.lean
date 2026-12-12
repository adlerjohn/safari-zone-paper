import Safari.Lower.Cert
import Safari.Bound.Cert

/-!
# The table strategy attains `Vstar`

`Ek T k c w` is the capture probability within `T` turns of the table strategy
from controller state `k`, against weights `w` over the hidden counter of
context `c`.  It is what `J` (hence `capW`) computes for the table strategy,
and the checked lower-bound certificate gives its exact value.
-/

namespace Safari

open BigOperators Finset

theorem tableStrategy_eq (h : List Obs) : tableStrategy h = actK (h.foldl ctrlStep ctrlStart) := rfl

/-- Capture probability of the table strategy from a controller state. -/
noncomputable def Ek (maxHP : ℕ) : ℕ → Ctrl → Ctx → (Fin 6 → ℚ) → ℚ
  | 0, _, _, _ => 0
  | T + 1, k, c, w =>
    Rw (specTurn chansey maxHP) emb c (actK k) w +
      ∑ o, Ek maxHP T (ctrlStep k o) (next c (actK k) o)
        (post (specTurn chansey maxHP) emb idx next c (actK k) o w)

theorem J_table_eq_Ek (maxHP : ℕ) :
    ∀ T h c w, J (specTurn chansey maxHP) emb tableStrategy T h c w =
      Ek maxHP T (h.foldl ctrlStep ctrlStart) c w := by
  intro T
  induction T with
  | zero => intro h c w; simp [J, capW, Ek]
  | succ T ih =>
    intro h c w
    rw [J_succ _ emb idx next (closed_spec maxHP), Ek, tableStrategy_eq]
    congr 1
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [ih]
    simp [List.foldl_append]

theorem Ek_smul {maxHP : ℕ} (hHP : 1 ≤ maxHP) :
    ∀ T k c (w : Fin 6 → ℚ) (l : ℚ), Ek maxHP T k c (fun v => l * w v) = l * Ek maxHP T k c w := by
  intro T
  induction T with
  | zero => intro k c w l; simp [Ek]
  | succ T ih =>
    intro k c w l
    simp only [Ek]
    rw [Rw_eq hHP, Rw_eq hHP]
    simp_rw [post_eq hHP]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun v _ => ?_; ring
    · refine Finset.sum_congr rfl fun o _ => ?_
      rw [← ih]
      congr 1; funext v'; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_; ring

theorem Ek_zero {maxHP : ℕ} (hHP : 1 ≤ maxHP) (T : ℕ) (k : Ctrl) (c : Ctx) :
    Ek maxHP T k c (fun _ => 0) = 0 := by
  have := Ek_smul hHP T k c (fun _ => 0) 0
  simpa using this

theorem ofFn_belAt (β : Bel) (hlen : β.length = 6) :
    List.ofFn (fun v : Fin 6 => belAt β v) = β := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    rw [List.getElem_ofFn]
    simp only [belAt]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

theorem kernF_nonneg' {maxHP : ℕ} (hHP : 1 ≤ maxHP) (c : Ctx) (v : Fin 6) (a : Act) (o : Obs)
    (v' : Fin 6) : 0 ≤ kernF c v a o v' := by
  rw [← kern_eq (maxHP := maxHP) hHP]; exact kern_nonneg _ _ _ _ _ _ _ _ _

theorem sum_filterMap {α β : Type} (l : List α) (g : α → Option β) (F : β → ℚ) :
    ((l.filterMap g).map F).sum = (l.map fun a => match g a with | some b => F b | none => 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
    cases g a <;> simp [ih]

theorem lentry_facts {D : LMemo} {k : Ctrl} {c : Ctx} {β : Bel} {x : ℚ} {r : ℕ}
    (h : checkLEntry D k c β x r = true) :
    β.length = 6 ∧ (∀ q ∈ β, 0 ≤ q) ∧ 1 ≤ r ∧
      (∀ s ∈ succsL k c β, ∃ x' r', D.get? s.2 = some (x', r') ∧ r' < r) ∧
      x = rwL c (actK k) β + ((succsL k c β).map fun s =>
        s.1 * ((D.get? s.2).map Prod.fst).getD 0).sum := by
  simp only [checkLEntry, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hlen, hnn⟩, hr⟩, hs, heq⟩ := h
  refine ⟨hlen, hnn, hr, fun s hs' => ?_, heq⟩
  have := hs s hs'
  split at this
  · rename_i x' r' hx; exact ⟨x', r', hx, by simpa using this⟩
  · simp at this

theorem lmemo_entry {D : LMemo}
    (hall : ∀ e ∈ D.toList, checkLEntry D e.1.1 e.1.2.1 e.1.2.2 e.2.1 e.2.2 = true)
    {k : Ctrl} {c : Ctx} {β : Bel} {x : ℚ} {r : ℕ} (hx : D.get? (k, c, β) = some (x, r)) :
    checkLEntry D k c β x r = true := by
  have hm : ((k, c, β), (x, r)) ∈ D.toList :=
    Std.HashMap.mem_toList_iff_getElem?_eq_some.2 (by rw [← Std.HashMap.get?_eq_getElem?]; exact hx)
  exact hall _ hm

/-- Checked states have their certified value once the horizon reaches their rank. -/
theorem Ek_entry {maxHP : ℕ} (hHP : 1 ≤ maxHP) {D : LMemo}
    (hall : ∀ e ∈ D.toList, checkLEntry D e.1.1 e.1.2.1 e.1.2.2 e.2.1 e.2.2 = true) :
    ∀ T k c β x r, D.get? (k, c, β) = some (x, r) → r ≤ T →
      Ek maxHP T k c (fun v => belAt β v) = x := by
  intro T
  induction T with
  | zero =>
    intro k c β x r hx hr
    have := (lentry_facts (lmemo_entry hall hx)).2.2.1
    omega
  | succ T ih =>
    intro k c β x r hx hr
    obtain ⟨hlen, hnn, -, hsucc, heq⟩ := lentry_facts (lmemo_entry hall hx)
    obtain ⟨wβ, rfl⟩ : ∃ wβ : Fin 6 → ℚ, β = List.ofFn wβ := ⟨_, (ofFn_belAt β hlen).symm⟩
    have hβ : ∀ v, 0 ≤ wβ v := fun v => hnn _ (List.mem_ofFn.2 ⟨v, rfl⟩)
    simp only [belAt_ofFn]
    simp only [Ek]
    rw [heq, Rw_eq hHP, rwL_ofFn]
    congr 1
    simp_rw [post_eq hHP]
    rw [sum_obs_rel (actK k) _ (fun o ho => by
      simp only [kernF_off c _ _ o _ ho, fun_sum_zero]; exact Ek_zero hHP _ _ _)]
    unfold succsL
    rw [sum_filterMap]
    refine congrArg List.sum (List.map_congr_left fun o ho => ?_)
    simp only [postL_ofFn]
    set P : Fin 6 → ℚ := fun v' => ∑ v, wβ v * kernF c v (actK k) o v' with hP
    have hPnn : ∀ v', 0 ≤ P v' := fun v' =>
      Finset.sum_nonneg fun v _ => mul_nonneg (hβ v) (kernF_nonneg' hHP _ _ _ _ _)
    by_cases ht : (List.ofFn P).sum = 0
    · simp only [ht, if_true]
      have hz : ∀ v', P v' = 0 := by
        rw [sum_ofFn6] at ht
        exact fun v' => (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hPnn u)).1 ht v'
          (Finset.mem_univ _)
      have : P = fun _ => 0 := funext hz
      rw [this]; exact Ek_zero hHP _ _ _
    · simp only [ht, if_false]
      have hmem : ((List.ofFn P).sum, (ctrlStep k o, next c (actK k) o, normL (List.ofFn P))) ∈
          succsL k c (List.ofFn wβ) := by
        unfold succsL
        rw [List.mem_filterMap]
        refine ⟨o, ho, ?_⟩
        simp only [postL_ofFn, ← hP, ht, if_false]
      obtain ⟨x', r', hx', hr'⟩ := hsucc _ hmem
      simp only at hx'
      rw [hx']
      simp only [Option.map_some, Option.getD_some]
      have hPn : P = fun v' => (List.ofFn P).sum * belAt (normL (List.ofFn P)) v' := by
        funext v'
        rw [normL_ofFn, belAt_ofFn, sum_ofFn6]
        rw [sum_ofFn6] at ht
        field_simp
      conv_lhs => rw [hPn]
      rw [Ek_smul hHP]
      congr 1
      exact ih _ _ _ _ _ hx' (by omega)

/-- **Lower bound (spec level).** -/
theorem lower_of_check {maxHP : ℕ} (hHP : 1 ≤ maxHP) {D : LMemo}
    (h : checkLower D Tmax = true) (T : ℕ) (hT : Tmax ≤ T) :
    capW (specTurn chansey maxHP) tableStrategy T [] (initState chansey 30) = Vstar := by
  simp only [checkLower, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hall, hroot⟩ := h
  split at hroot
  · rename_i x r hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hroot
    obtain ⟨rfl, hr⟩ := hroot
    have hinit : initState chansey 30 = emb rootCtxL 0 := rfl
    rw [hinit, ← J_single, J_table_eq_Ek]
    have hs : (Pi.single (0 : Fin 6) (1 : ℚ)) = fun v => belAt rootBel v := by
      funext v; fin_cases v <;> rfl
    simp only [List.foldl_nil, hs]
    exact Ek_entry hHP hall T _ _ _ _ _ hx (by omega)
  · simp at hroot

end Safari
