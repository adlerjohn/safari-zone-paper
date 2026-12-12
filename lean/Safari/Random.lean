import Safari.Rows
import Safari.Bound.LinearR

/-!
# Randomizing does not help

The upper-bound certificate checked by `cert30_ok` bounds randomized
strategies too: `JR_le` has the same hypotheses as `J_le`, which the
certificate already satisfies.  `upper_at_R` is `upper_at` for randomized
strategies, and `main_random : MainStatementRandom` follows as `main_spec`
and `main_table` do.
-/

namespace Safari

open BigOperators Finset

/-- The certificate's function `U` at a watching context, against a point
mass, is the value stored there. -/
theorem Ucert_single {M : Memo} {V : VTab} {c : Ctx} {x : ℚ}
    (hx : M.get? (c, rootBel) = some x) : Ucert M V c (Pi.single 0 1) = x := by
  simp only [Ucert, Uval, ofFn_single]
  have hs : rootBel.sum = 1 := by simp [rootBel]
  rw [hs, if_neg one_ne_zero, one_mul, normL_rootBel]
  unfold Uhat
  rw [hx]

section
variable {N : ℕ} {T : KTab} {M : Memo} {V : VTab} {maxHP : ℕ}

/-- The certificate bounds every randomized observable strategy from every
watching context it stores. -/
theorem upper_at_R (hHP : 1 ≤ maxHP) (hk : checkKern N T = true)
    (hf : checkFull N kernF V = true)
    (he : ∀ e ∈ M.toList, checkEntry N (kernT T) (kernQT T) M V e.1.1 e.1.2 e.2 = true)
    {c : Ctx} (hc : inScope N c = true) {x : ℚ} (hx : M.get? (c, rootBel) = some x)
    (σ : RStrategy) (Tn : ℕ) :
    capR (specTurn chansey maxHP) σ Tn [] (emb c 0) ≤ x := by
  rw [← JR_single]
  have hJ := JR_le (specTurn chansey maxHP) emb idx next (closed_spec maxHP) (Ucert M V)
    (fun c => inScope N c = true) (fun c a o hc => inScope_next a o hc)
    (fun c w hc hw => (Ucert_bounds he hf hc w hw).1)
    (fun c w a hc hw => bellman hHP hk he hf hc w hw a) σ Tn [] c
    (Pi.single 0 1) hc (fun v => by rw [Pi.single_apply]; split_ifs <;> norm_num)
  rw [Ucert_single hx] at hJ
  exact hJ

end

/-- **Randomizing does not help.** -/
theorem main_random : MainStatementRandom := by
  intro maxHP hHP _
  obtain ⟨hk, hf, he, x, hx, hxb⟩ := check_parts cert30_ok
  refine ⟨fun σ T => ?_, fun n F hn1 hn2 hF σ T => ?_⟩
  · have hroot : initState chansey 30 = emb ⟨30, chanseyF0, .bt⟩ 0 := rfl
    have hsc : inScope 30 ⟨30, chanseyF0, .bt⟩ = true := by
      rw [inScope_iff]; exact ⟨le_rfl, factorSet_F0⟩
    rw [hroot]
    exact le_trans (upper_at_R hHP hk hf he hsc hx σ T) (by exact_mod_cast hxb)
  · obtain ⟨y, hy, hl⟩ := row_cert hn1 hn2 hF
    have hcp : checkpoint n F = emb ⟨n, F, .bt⟩ 0 := rfl
    rw [hl maxHP hHP Tmax le_rfl, hcp]
    exact upper_at_R hHP hk hf he (row_scope hn2 hF) hy σ T

end Safari
