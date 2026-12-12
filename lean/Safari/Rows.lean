import Safari.Cert30
import Safari.Lower.Proof
import Safari.Statement.Rows

/-!
# Every row of the table is optimal

The upper-bound certificate checked by `cert30_ok` stores a value for every
watching context with at most 30 balls, and its soundness argument
(`upper_of_check`) works from any of them (`upper_at`).  The table
certificate checked by `rows30_ok` gives the table strategy's exact value from
each of the 60 checkpoints `1 ≤ n ≤ 30`, `F ∈ {2, 3}` (`lower_at`), and the
check confirms that it equals the upper bound there.  Together they prove
`MainStatementTable`.
-/

namespace Safari

open BigOperators Finset

section
variable {N : ℕ} {T : KTab} {M : Memo} {V : VTab} {maxHP : ℕ}

/-- The certificate bounds every observable strategy from every watching
context it stores. -/
theorem upper_at (hHP : 1 ≤ maxHP) (hk : checkKern N T = true)
    (hf : checkFull N kernF V = true)
    (he : ∀ e ∈ M.toList, checkEntry N (kernT T) (kernQT T) M V e.1.1 e.1.2 e.2 = true)
    {c : Ctx} (hc : inScope N c = true) {x : ℚ} (hx : M.get? (c, rootBel) = some x)
    (σ : Strategy) (Tn : ℕ) :
    capW (specTurn chansey maxHP) σ Tn [] (emb c 0) ≤ x := by
  rw [← J_single]
  have hJ := J_le (specTurn chansey maxHP) emb idx next (closed_spec maxHP) (Ucert M V)
    (fun c => inScope N c = true) (fun c a o hc => inScope_next a o hc)
    (fun c w hc hw => (Ucert_bounds he hf hc w hw).1)
    (fun c w a hc hw => bellman hHP hk he hf hc w hw a) σ Tn [] c
    (Pi.single 0 1) hc (fun v => by rw [Pi.single_apply]; split_ifs <;> norm_num)
  refine le_trans hJ (le_of_eq ?_)
  simp only [Ucert, Uval, ofFn_single]
  have hs : rootBel.sum = 1 := by simp [rootBel]
  rw [hs, if_neg one_ne_zero, one_mul, normL_rootBel]
  unfold Uhat
  rw [hx]

end

/-- `J` of the table strategy started from controller state `k0`. -/
theorem J_tableAt_eq_Ek (maxHP : ℕ) (k0 : Ctrl) :
    ∀ T h c w, J (specTurn chansey maxHP) emb (fun h => actK (h.foldl ctrlStep k0)) T h c w =
      Ek maxHP T (h.foldl ctrlStep k0) c w := by
  intro T
  induction T with
  | zero => intro h c w; simp [J, capW, Ek]
  | succ T ih =>
    intro h c w
    rw [J_succ _ emb idx next (closed_spec maxHP), Ek]
    congr 1
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [ih]
    simp [List.foldl_append]

/-- The table strategy started from a checked state attains its certified value
once the horizon reaches its rank. -/
theorem lower_at {maxHP : ℕ} (hHP : 1 ≤ maxHP) {D : LMemo}
    (hall : ∀ e ∈ D.toList, checkLEntry D e.1.1 e.1.2.1 e.1.2.2 e.2.1 e.2.2 = true)
    {k0 : Ctrl} {c : Ctx} {x : ℚ} {r : ℕ} (hx : D.get? (k0, c, rootBel) = some (x, r))
    (T : ℕ) (hT : r ≤ T) :
    capW (specTurn chansey maxHP) (fun h => actK (h.foldl ctrlStep k0)) T [] (emb c 0) = x := by
  rw [← J_single, J_tableAt_eq_Ek]
  have hs : (Pi.single (0 : Fin 6) (1 : ℚ)) = fun v => belAt rootBel v := by
    funext v; fin_cases v <;> rfl
  simp only [List.foldl_nil, hs]
  exact Ek_entry hHP hall T _ _ _ _ _ hx hT

theorem tableRoots_mem {n F : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 30) (hF : F = 2 ∨ F = 3) :
    (n, F) ∈ tableRoots 30 := by
  simp only [tableRoots, List.mem_flatMap, List.mem_range, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false]
  exact ⟨n - 1, by omega, by omega⟩

/-- What the checks give for one row: the upper-bound certificate's value at
the checkpoint, which the table attains. -/
theorem row_cert {n F : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 30) (hF : F = 2 ∨ F = 3) :
    ∃ x, cert30.M.get? (⟨n, F, .bt⟩, rootBel) = some x ∧
      ∀ maxHP, 1 ≤ maxHP → ∀ T, Tmax ≤ T →
        capW (specTurn chansey maxHP) (tableStrategyAt n F) T [] (checkpoint n F) = x := by
  have h := rows30_ok
  simp only [checkRows, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hall, hroots⟩ := h
  have hr := hroots _ (tableRoots_mem hn1 hn2 hF)
  unfold checkRoot at hr
  split at hr
  · rename_i x r y hx hy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨rfl, hrT⟩ := hr
    have hcp : checkpoint n F = emb ⟨n, F, .bt⟩ 0 := rfl
    refine ⟨x, hy, fun maxHP hHP T hT => ?_⟩
    rw [hcp]; exact lower_at hHP hall hx T (by omega)
  · simp at hr

theorem row_scope {n F : ℕ} (hn2 : n ≤ 30) (hF : F = 2 ∨ F = 3) :
    inScope 30 ⟨n, F, .bt⟩ = true := by
  rw [inScope_iff]
  exact ⟨hn2, by rcases hF with rfl | rfl <;> simp [factorSet]⟩

/-- **Every row of the table is optimal.** -/
theorem main_table : MainStatementTable := by
  intro n F hn1 hn2 hF
  obtain ⟨x, hy, hl⟩ := row_cert hn1 hn2 hF
  obtain ⟨hk, hf, he, -⟩ := check_parts cert30_ok
  have hcp : checkpoint n F = emb ⟨n, F, .bt⟩ 0 := rfl
  refine ⟨x, fun maxHP hHP _ => ⟨fun σ T => ?_, fun T hT => hl maxHP hHP T hT⟩⟩
  rw [hcp]; exact upper_at hHP hk hf he (row_scope hn2 hF) hy σ T

end Safari
