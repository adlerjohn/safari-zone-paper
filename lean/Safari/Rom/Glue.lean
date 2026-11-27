import Safari.Statement.Rom
import Safari.Main
import Safari.Bound.Cert

/-!
# From routine agreement to the ROM-level theorem

If, for every history, the ROM routines give the same turn as the spec on every
reachable state (`emb c v` with `c` in scope), then the ROM turn has the same
capture probability as the spec turn, and `MainStatementRom` follows from
`main_spec`.
-/

namespace Safari

open SafariRom

theorem stepVal_map {S T : Type} (k : Obs → T → ℚ) (f : S → T) (x : Step S) :
    stepVal k (x.map f) = stepVal (fun o s => k o (f s)) x := by
  cases x <;> rfl

theorem capW_hist {maxHP : ℕ} (R : List (Act × Draws) → Routines)
    (hagree : ∀ hist c v, inScope 30 c = true → ∀ a d,
      turnOf (R hist) (emb c v) a d = specTurn chansey maxHP (emb c v) a d)
    (σ : Strategy) (T : ℕ) :
    ∀ (h : List Obs) (c : Ctx) (v : Fin 6) (hist : List (Act × Draws)), inScope 30 c = true →
      capW (fun p a d => (turnOf (R p.2) p.1 a d).map fun s => (s, p.2 ++ [(a, d)]))
          σ T h (emb c v, hist) =
        capW (specTurn chansey maxHP) σ T h (emb c v) := by
  induction T with
  | zero => intros; rfl
  | succ T ih =>
    intro h c v hist hc
    rw [capW_succ, capW_succ]
    refine congrArg (· / (65536 ^ 5 : ℚ)) (Finset.sum_congr rfl fun d _ => ?_)
    simp only
    rw [hagree hist c v hc, stepVal_map]
    generalize hx : specTurn chansey maxHP (emb c v) (σ h) d = x
    cases x with
    | cont o s' =>
      simp only [stepVal]
      rw [← closed_spec maxHP c v (σ h) d o s' hx]
      exact ih _ _ _ _ (inScope_next _ _ hc)
    | _ => rfl

/-- The ROM-level theorem, given that the ROM routines agree with the spec on
reachable states. -/
theorem main_rom_of_agree
    (hagree : ∀ (cfg : Thumb.Cfg) (rom : Thumb.Mem), RomMatches rom → ∀ e : Env, e.Valid →
      ∀ hist c v, inScope 30 c = true → ∀ a d,
        turnOf (romRoutines cfg rom (e.calls hist)) (emb c v) a d =
          specTurn chansey e.maxHP (emb c v) a d) :
    MainStatementRom := by
  intro cfg rom hrom e he
  have hroot : inScope 30 rootCtx = true := by decide
  have key : ∀ σ T, capW (romTurn cfg rom e) σ T [] (initState chansey 30, []) =
      capW (specTurn chansey e.maxHP) σ T [] (initState chansey 30) := by
    intro σ T
    rw [← emb_root]
    exact capW_hist (fun hist => romRoutines cfg rom (e.calls hist))
      (hagree cfg rom hrom e he) σ T [] rootCtx 0 [] hroot
  obtain ⟨h1, h2, -⟩ := he
  refine ⟨fun σ T => ?_, fun T hT => ?_⟩
  · rw [key]; exact (main_spec e.maxHP h1 h2).1 σ T
  · rw [key]; exact (main_spec e.maxHP h1 h2).2 T hT

end Safari
