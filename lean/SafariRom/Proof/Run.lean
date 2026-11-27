import SafariRom.Proof.Intercept

/-!
# The executor is sound

`arun_sound`: if the symbolic executor stops after a run from `A`, every
concrete state described by `A` reaches, through allowed addresses, a state
described by the final abstract state, in at most the counted number of steps.
-/

set_option linter.unusedSimpArgs false

namespace SafariRom.Sym

open Thumb Gba

section
variable {cx : ExCtx} {ρ : Nat → W} {rest : List Nat} {ram0 : Mem}

theorem stepHW_eq (cfg : Cfg) (rom : Mem) (hrom : RomOK cx rom) {s : State} {pcw : W}
    (hp : s.r 15 = pcw) {p : Nat × Nat} (hp' : p ∈ codeRegions) (h1 : p.1 ≤ pcw.toNat)
    (h2 : pcw.toNat + 2 ≤ p.1 + p.2) (heven : pcw.toNat % 2 = 0) (hhas : fpHas cx pcw.toNat 2 = true)
    {i : Instr} (hi : decode (rd16 (fpMem cx) pcw) = some i) :
    stepHW cfg rom s = exec cfg rom s i := by
  have hf := fetch_fp hrom hp' h1 h2 heven hhas
  simp only [stepHW, State.pc, hp, hf, hi]

theorem gbaStep_exec (cfg : Cfg) (rom : Mem) (junk : Nat → Junk) {g : GState} {pcw : W}
    (hp : g.cpu.r 15 = pcw) (hnR : pcw.toNat ≠ sym_Random) (hnG : pcw.toNat ≠ sym_GetMonData2)
    {s' : State} (hs : stepHW cfg rom g.cpu = .ok s') :
    gbaStep cfg rom junk g = .ok ⟨s', g.draws, g.calls⟩ := by
  have hR : g.cpu.pc ≠ BitVec.ofNat 32 sym_Random := by
    intro e; apply hnR; rw [← hp]; exact congrArg BitVec.toNat e ▸ by simp [sym_Random]
  have hG : g.cpu.pc ≠ BitVec.ofNat 32 sym_GetMonData2 := by
    intro e; apply hnG; rw [← hp]; exact congrArg BitVec.toNat e ▸ by simp [sym_GetMonData2]
  simp only [gbaStep, hR, hG, ite_false, hs]

theorem astep_sound (cfg : Cfg) (rom : Mem) (junk : Nat → Junk) (hs : Sat cx ρ)
    (hrom : RomOK cx rom) (hcode : cx.code = codeRegions)
    (hC : cx.contracts = true → ContractsOK cfg rom junk cx.divA)
    {A : AState} {g : GState} (hc : Conc cx ρ rest A g ram0) {B : AState} {k : Nat}
    (h : astep cx A = some (B, k)) :
    ∃ g', ReachLe cfg rom junk g k g' ∧ Conc cx ρ rest B g' ram0 := by
  unfold astep at h
  split at h
  · rename_i pcw hpc
    have hp15 := pc_eq hc hpc
    by_cases ha : pcw.toNat = sym_Random
    · -- Random
      simp only [ha, ↓reduceIte] at h
      cases hd : A.draws with
      | nil => simp [hd] at h
      | cons d ds =>
        cases hr : retFrom A with
        | none => simp [hd, hr] at h
        | some r =>
          simp [hd, hr] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨g', hR, hc'⟩ := random_sound cfg rom junk hs hc hpc ha hd hr
          exact ⟨g', ⟨1, Nat.le_refl _, hR⟩, hc'⟩
    simp only [ha, ↓reduceIte] at h
    by_cases hg : pcw.toNat = sym_GetMonData2
    · -- GetMonData2
      simp only [hg, ↓reduceIte] at h
      by_cases hcond : A.regs 0 = .val (BitVec.ofNat 32 sym_gEnemyParty) ∧
          A.regs 1 = .val (BitVec.ofNat 32 MON_DATA_SPECIES)
      · simp only [hcond, and_self, ↓reduceIte] at h
        cases hr : retFrom A with
        | none => simp [hr] at h
        | some r =>
          cases hw : spWin cx A (-0x200) 0 with
          | none => simp [hr, hw] at h
          | some w =>
            simp [hr, hw] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨g', hR, hc'⟩ := gmd_sound cfg rom junk hs hc hpc hg hcond.1 hcond.2 hr hw
            exact ⟨g', ⟨1, Nat.le_refl _, hR⟩, hc'⟩
      · simp only [hcond, ↓reduceIte] at h; simp at h
    simp only [hg, ↓reduceIte] at h
    by_cases hcon : (cx.contracts && (contractResult cx A pcw.toNat).isSome) = true
    · -- a contracted call
      simp only [hcon, ↓reduceIte] at h
      simp only [Bool.and_eq_true] at hcon
      cases hres : contractResult cx A pcw.toNat with
      | none => simp [hres] at hcon
      | some res =>
        cases hr : retFrom A with
        | none => simp [hres, hr] at h
        | some r =>
          cases hw : spWin cx A (-4) 0 with
          | none => simp [hres, hr, hw] at h
          | some w =>
            simp [hres, hr, hw] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨n, hn, g', hR, hc'⟩ :=
              contract_sound cfg rom junk hs (hC hcon.1) hc hpc hres hr hw
            exact ⟨g', ⟨n, hn, hR⟩, hc'⟩
    · -- an instruction from the footprint
      simp only [hcon, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hcodeok : ((!cx.code.any fun p => decide (p.1 ≤ pcw.toNat ∧ pcw.toNat + 2 ≤ p.1 + p.2)) ||
          decide (pcw.toNat % 2 ≠ 0)) = true
      · simp only [hcodeok, ↓reduceIte] at h; simp at h
      simp only [hcodeok, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, Bool.not_eq_false,
        Decidable.not_not] at hcodeok
      obtain ⟨hany, heven⟩ := hcodeok
      cases hhas : fpHas cx pcw.toNat 2 with
      | false => simp [hhas] at h
      | true =>
      simp only [hhas, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      rw [hcode] at hany
      obtain ⟨p, hp, hp1, hp2⟩ : ∃ p ∈ codeRegions, p.1 ≤ pcw.toNat ∧ pcw.toNat + 2 ≤ p.1 + p.2 := by
        simpa using hany
      have hal : allowed pcw = true :=
        allowed_of_code (by simp only [List.any_eq_true, decide_eq_true_eq]; exact ⟨p, hp, hp1, hp2⟩)
      cases hdec : decode (rd16 (fpMem cx) pcw) with
      | none => simp [hdec] at h
      | some i =>
        have hstep := stepHW_eq cfg rom hrom (s := g.cpu) hp15 hp hp1 hp2 heven hhas hdec
        simp only [hdec, Option.bind_eq_bind, Option.bind_some] at h
        split at h
        · -- svc 8
          cases hx : valOf (A.regs 0) with
          | none => simp [hx] at h
          | some x =>
            simp [hx] at h
            obtain ⟨rfl, rfl⟩ := h
            have hx' : A.regs 0 = .val x := by
              unfold valOf at hx; split at hx <;> simp_all
            have hsw : stepHW cfg rom g.cpu = .swi 8 (g.cpu.set 15 (pcw + 2)) := by
              rw [hstep]; simp [exec, State.pc, hp15]
            obtain ⟨g', hR, hc'⟩ := swi_sound cfg rom junk hs hc hpc ha hg hal hsw hx'
            exact ⟨g', ⟨1, Nat.le_refl _, hR⟩, hc'⟩
        · have hex : ∀ B', (if nonMem i = true then aNonMem cx A pcw i else aMem cx A pcw i) = some B' →
              ∃ s', exec cfg rom g.cpu i = .ok s' ∧ Conc cx ρ rest B' ⟨s', g.draws, g.calls⟩ ram0 := by
            intro B' hB
            cases hnm : nonMem i with
            | true =>
              simp only [hnm, ↓reduceIte] at hB
              unfold aNonMem at hB
              by_cases hall : ((regsRead i).all fun j => (valOf (A.get j)).isSome) = true
              · simp only [hall, ↓reduceIte] at hB
                exact concreteStep_sound cfg rom hc hpc hnm hB
              · simp only [hall, Bool.false_eq_true, ↓reduceIte] at hB
                exact symbolicStep_sound cfg rom hs hc hpc hnm hB
            | false =>
              simp only [hnm, Bool.false_eq_true, ↓reduceIte] at hB
              exact aMem_sound cfg rom hs hrom hc hpc hB
          have hk : ∃ B', (if nonMem i = true then aNonMem cx A pcw i else aMem cx A pcw i) = some B' ∧
              B = B' ∧ k = 1 := by
            cases hnm : nonMem i with
            | true =>
              simp only [hnm, ↓reduceIte, Option.bind_eq_bind] at h ⊢
              cases hB : aNonMem cx A pcw i with
              | none => simp [hB] at h
              | some B' => simp only [hB, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨B', rfl, h.1.symm, h.2.symm⟩
            | false =>
              simp only [hnm, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind] at h ⊢
              cases hB : aMem cx A pcw i with
              | none => simp [hB] at h
              | some B' => simp only [hB, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨B', rfl, h.1.symm, h.2.symm⟩
          obtain ⟨B', hB, hBe, rfl⟩ := hk
          rw [hBe]
          obtain ⟨s', hs', hc'⟩ := hex B' hB
          refine ⟨⟨s', g.draws, g.calls⟩, ⟨1, Nat.le_refl _, Reach.one ?_ ?_⟩, hc'⟩
          · show allowed (g.cpu.r 15) = true; rw [hp15]; exact hal
          · exact gbaStep_exec cfg rom junk hp15 ha hg (by rw [hstep]; exact hs')
  · simp at h

theorem compact_eq (A : AState) : A.compact = A := by
  cases A
  simp only [AState.compact, AState.mk.injEq, and_true]
  funext j; simp

theorem conc_compact {A : AState} {g : GState} (hc : Conc cx ρ rest A g ram0) :
    Conc cx ρ rest A.compact g ram0 := by
  rw [compact_eq]; exact hc

theorem arun_sound (cfg : Cfg) (rom : Mem) (junk : Nat → Junk) (hs : Sat cx ρ)
    (hrom : RomOK cx rom) (hcode : cx.code = codeRegions)
    (hC : cx.contracts = true → ContractsOK cfg rom junk cx.divA) :
    ∀ (fuel : Nat) (A : AState) (g : GState) (B : AState) (n : Nat),
      Conc cx ρ rest A g ram0 → arun cx fuel A = some (B, n) →
      ∃ g', ReachLe cfg rom junk g n g' ∧ Conc cx ρ rest B g' ram0 ∧ stopped cx B.pc = true := by
  intro fuel
  induction fuel with
  | zero => intro A g B n _ h; simp [arun] at h
  | succ f ih =>
    intro A g B n hc h
    simp only [arun] at h
    split at h
    · rename_i hst
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨g, ReachLe.refl g, hc, hst⟩
    · cases hst : astep cx A with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨B1, k⟩ := p
        cases hr : arun cx f B1.compact with
        | none => simp [hst, hr] at h
        | some q =>
          obtain ⟨C, m⟩ := q
          simp [hst, hr] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨g1, hR1, hc1⟩ := astep_sound cfg rom junk hs hrom hcode hC hc hst
          obtain ⟨g2, hR2, hc2, hstop⟩ := ih B1.compact g1 _ m (conc_compact hc1) hr
          exact ⟨g2, hR1.trans hR2, hc2, hstop⟩

end

end SafariRom.Sym
