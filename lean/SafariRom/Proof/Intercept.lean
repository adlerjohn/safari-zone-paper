import SafariRom.Proof.MemInstr

/-!
# Intercepted calls, the BIOS square root, and contracted calls are sound
-/

set_option linter.unusedSimpArgs false

namespace SafariRom.Sym

open Thumb Gba

/-! ## What the contracts guarantee (proved in `Proof/Contracts.lean`) -/

/-- The concrete state at a call into a contracted routine. -/
def CallPre (g : GState) (entry : Nat) : Prop :=
  g.cpu.pc = BitVec.ofNat 32 entry ∧ (g.cpu.r 14).getLsbD 0 = true ∧
    (g.cpu.r 13).toNat % 4 = 0 ∧ 0x03007000 ≤ (g.cpu.r 13).toNat ∧ (g.cpu.r 13).toNat ≤ 0x03007E40

/-- What a contracted call leaves: the result in r0, the callee-saved registers,
the return, RAM outside `[sp-4, sp)`, and the draws unchanged. -/
def CallPost (g g' : GState) (r0 : W) : Prop :=
  g'.cpu.r 0 = r0 ∧ g'.cpu.r 15 = g.cpu.r 14 &&& ~~~1 ∧
    (∀ j : Fin 16, 4 ≤ j.val → j.val ≤ 11 → g'.cpu.r j = g.cpu.r j) ∧
    g'.cpu.r 13 = g.cpu.r 13 ∧ g'.cpu.r 14 = g.cpu.r 14 ∧
    (∀ a : W, ¬ ((g.cpu.r 13).toNat - 4 ≤ a.toNat ∧ a.toNat < (g.cpu.r 13).toNat) →
      g'.cpu.ram a = g.cpu.ram a) ∧
    g'.draws = g.draws

def ContractsOK (cfg : Cfg) (rom : Mem) (junk : Nat → Junk) (divA : List Nat) : Prop :=
  (∀ (g : GState) (x m : Nat), CallPre g umodEntry → g.cpu.r 0 = BitVec.ofNat 32 x → x < 65536 →
      g.cpu.r 1 = BitVec.ofNat 32 m → (m = 5 ∨ m = 100) →
      ∃ n ≤ contractSteps, ∃ g', Reach cfg rom junk g n g' ∧ CallPost g g' (BitVec.ofNat 32 (x % m))) ∧
  (∀ (g : GState) (ka M : W), CallPre g divEntry → divA.contains ka.toNat = true →
      1 ≤ M.toNat → M.toNat ≤ 65535 → g.cpu.r 0 = ka * M → g.cpu.r 1 = 3 * M →
      ∃ n ≤ contractSteps, ∃ g', Reach cfg rom junk g n g' ∧
        CallPost g g' (BitVec.ofNat 32 (ka.toNat / 3)))

section
variable {cx : ExCtx} {ρ : Nat → W} {rest : List Nat} {ram0 : Mem}

theorem clobber_r (j : Junk) (s : State) (lo hi : Nat) (i : Fin 16) :
    (clobber j s lo hi).r i = if i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 12 then j.r i else s.r i := rfl

@[simp] theorem clobberRegs_pc (A : AState) : (clobberRegs A).pc = A.pc := rfl
@[simp] theorem clobberRegs_cells (A : AState) : (clobberRegs A).cells = A.cells := rfl
@[simp] theorem clobberRegs_ws (A : AState) : (clobberRegs A).ws = A.ws := rfl
@[simp] theorem clobberRegs_draws (A : AState) : (clobberRegs A).draws = A.draws := rfl

/-- After an intercept: r0 the result, r1–r3, r12 and the flags unknown. -/
theorem conc_clob {A : AState} {g : GState} (hc : Conc cx ρ rest A g ram0) (j : Junk) (lo hi : Nat)
    {v : AV} {y : W} (hv : v.Holds ρ y) :
    Conc cx ρ rest (clobberRegs (A.set 0 v))
      ⟨{ (clobber j g.cpu lo hi).set 0 y with ram := g.cpu.ram }, g.draws, g.calls⟩ ram0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hc.cells, hc.draws, hc.frame⟩
  · intro k hk
    simp only [clobberRegs, AState.noFlags, AState.set_regs, State.set_r, clobber_r]
    by_cases h0 : k = 0
    · subst h0; simp; exact hv
    · by_cases h1 : k = 1 <;> by_cases h2 : k = 2 <;> by_cases h3 : k = 3 <;> by_cases h12 : k = 12 <;>
        simp_all
      exact hc.regs k hk
  · have := hc.pc
    simp only [clobberRegs, AState.noFlags, AState.set, State.set_r, clobber_r]
    simpa using this
  all_goals (intro b hb; simp [clobberRegs, AState.noFlags] at hb)

/-- Set the pc (and the draws) after an intercept. -/
theorem conc_ret {B : AState} {g : GState} (hc : Conc cx ρ rest B g ram0) {r : AV} {pc : W}
    (hr : r.Holds ρ pc) {ds : List Nat} {rs : List Nat} (hds : rs = ds.map (fun i => (ρ i).toNat) ++ rest)
    (calls : Nat) :
    Conc cx ρ rest { B with pc := r, draws := ds } ⟨g.cpu.set 15 pc, rs, calls⟩ ram0 := by
  refine ⟨?_, by simpa using hr, hc.n, hc.z, hc.c, hc.v, hc.cells, hds, hc.frame⟩
  intro k hk; simp only [State.set_r, hk, ite_false]; exact hc.regs k hk

theorem retFrom_some {A : AState} {r : AV} (h : retFrom A = some r) :
    ∃ w, A.regs 14 = .val w ∧ w.getLsbD 0 = true ∧ r = .val (w &&& ~~~1) := by
  unfold retFrom at h
  split at h
  · rename_i w hw
    split at h
    · rename_i hb; simp only [Option.some.injEq] at h; exact ⟨w, hw, hb, h.symm⟩
    · simp at h
  · simp at h

theorem clobber_window (j : Junk) (s : State) (lo hi : Nat) (x : W)
    (h : ¬ (lo ≤ x.toNat ∧ x.toNat < hi)) : (clobber j s lo hi).ram x = s.ram x := by
  simp [clobber, h]

theorem gbaStep_random (cfg : Cfg) (rom : Mem) (junk : Nat → Junk) {g : GState}
    (hpc : g.cpu.pc = BitVec.ofNat 32 sym_Random) {r : Nat} {rs : List Nat} (hd : g.draws = r :: rs)
    (hlr : (g.cpu.r 14).getLsbD 0 = true) :
    gbaStep cfg rom junk g = .ok ⟨((clobber (junk g.calls) g.cpu 0x03005000 0x03005004).set 0
        (BitVec.ofNat 32 r)).set 15 (g.cpu.r 14 &&& ~~~1), rs, g.calls + 1⟩ := by
  simp [gbaStep, hpc, hd, ret, State.set, clobber, hlr]

theorem random_sound (cfg : Cfg) (rom : Mem) (junk : Nat → Junk) (hs : Sat cx ρ)
    {A : AState} {g : GState} (hc : Conc cx ρ rest A g ram0) {pcw : W} (hpc : A.pc = .val pcw)
    (ha : pcw.toNat = sym_Random) {d : Nat} {ds : List Nat} (hd : A.draws = d :: ds)
    {r : AV} (hr : retFrom A = some r) :
    ∃ g', Reach cfg rom junk g 1 g' ∧
      Conc cx ρ rest { aforget cx (clobberRegs (A.set 0 (.lin d 1 0))) (.abs 0x03005000 0x03005004)
        with pc := r, draws := ds } g' ram0 := by
  obtain ⟨w, hw, hb, rfl⟩ := retFrom_some hr
  have hp15 := pc_eq hc hpc
  have h14 := hc.regs 14 (by decide); rw [hw] at h14; simp only [AV.Holds] at h14
  have hgd := hc.draws; rw [hd] at hgd; simp only [List.map_cons, List.cons_append] at hgd
  have hpcR : g.cpu.pc = BitVec.ofNat 32 sym_Random := by
    show g.cpu.r 15 = _; rw [hp15, ← ha]; simp
  have hlr : (g.cpu.r 14).getLsbD 0 = true := by rw [h14]; exact hb
  refine ⟨_, Reach.one ?_ (gbaStep_random cfg rom junk hpcR hgd hlr), ?_⟩
  · simp [allowed, hpcR, sym_Random]
  · have hv : (AV.lin d 1 0).Holds ρ (BitVec.ofNat 32 (ρ d).toNat) := by simp [AV.Holds]
    have h1 := conc_clob hc (junk g.calls) 0x03005000 0x03005004 hv
    have h2 := aforget_conc hs h1 (.abs 0x03005000 0x03005004)
      (m := (clobber (junk g.calls) g.cpu 0x03005000 0x03005004).ram)
      (fun x hx => by simp only [Win.Mem] at hx; exact clobber_window _ _ _ _ _ hx)
    have := conc_ret h2 (r := .val (w &&& ~~~1)) (pc := g.cpu.r 14 &&& ~~~1) (by simp [AV.Holds, h14])
      (ds := ds) (rs := ds.map (fun i => (ρ i).toNat) ++ rest) rfl (g.calls + 1)
    have e : g.draws = (ρ d).toNat :: (ds.map (fun i => (ρ i).toNat) ++ rest) := hgd
    simp only [hgd, List.cons.injEq] at e
    exact this

theorem spWin_sound (hs : Sat cx ρ) {A : AState} {g : GState} (hc : Conc cx ρ rest A g ram0)
    {lo : Int} {w : Win} (h : spWin cx A lo 0 = some w) :
    0 ≤ ((g.cpu.r 13).toNat : Int) + lo ∧
      ∀ x : W, ¬ w.Mem ρ x → ¬ (((g.cpu.r 13).toNat : Int) + lo ≤ x.toNat ∧ x.toNat < (g.cpu.r 13).toNat) := by
  have h13 := hc.regs 13 (by decide)
  unfold spWin at h
  split at h
  · rename_i i k o hr
    split at h
    · rename_i hcond
      obtain ⟨rfl, h1, h2, h3, -⟩ := hcond
      simp only [Option.some.injEq] at h; subst h
      rw [hr] at h13; simp only [AV.Holds] at h13
      have hl := (hs i).1; have hh := (hs i).2.1
      have hsp : ((g.cpu.r 13).toNat : Int) = (ρ i).toNat + o.toInt := by
        rw [h13]
        have e : (1 : W) * ρ i + o = ρ i + BitVec.ofInt 32 o.toInt := by simp
        rw [e]; exact toNat_ofInt_add _ _ (by omega) (by omega)
      refine ⟨by omega, fun x hx hin => hx ?_⟩
      simp only [Win.Mem]; omega
    · simp at h
  · rename_i wv hr
    split at h
    · rename_i hcond
      simp only [Option.some.injEq] at h; subst h
      rw [hr] at h13; simp only [AV.Holds] at h13; subst h13
      refine ⟨hcond.1, fun x hx hin => hx ?_⟩
      simp only [Win.Mem]; omega
    · simp at h
  · simp at h

theorem gbaStep_gmd (cfg : Cfg) (rom : Mem) (junk : Nat → Junk) {g : GState}
    (hpc : g.cpu.pc = BitVec.ofNat 32 sym_GetMonData2)
    (h0 : g.cpu.r 0 = BitVec.ofNat 32 sym_gEnemyParty) (h1 : g.cpu.r 1 = BitVec.ofNat 32 MON_DATA_SPECIES)
    (hlr : (g.cpu.r 14).getLsbD 0 = true) :
    gbaStep cfg rom junk g = .ok ⟨((clobber (junk g.calls) g.cpu ((g.cpu.r 13).toNat - 0x200)
        (g.cpu.r 13).toNat).set 0 (BitVec.ofNat 32 SPECIES_CHANSEY)).set 15 (g.cpu.r 14 &&& ~~~1),
        g.draws, g.calls + 1⟩ := by
  have hne : (BitVec.ofNat 32 sym_GetMonData2 : W) ≠ BitVec.ofNat 32 sym_Random := by decide
  simp [gbaStep, hpc, hne, h0, h1, ret, State.set, clobber, hlr]

theorem gmd_sound (cfg : Cfg) (rom : Mem) (junk : Nat → Junk) (hs : Sat cx ρ)
    {A : AState} {g : GState} (hc : Conc cx ρ rest A g ram0) {pcw : W} (hpc : A.pc = .val pcw)
    (ha : pcw.toNat = sym_GetMonData2)
    (h0 : A.regs 0 = .val (BitVec.ofNat 32 sym_gEnemyParty))
    (h1 : A.regs 1 = .val (BitVec.ofNat 32 MON_DATA_SPECIES))
    {r : AV} (hr : retFrom A = some r) {w : Win} (hw : spWin cx A (-0x200) 0 = some w) :
    ∃ g', Reach cfg rom junk g 1 g' ∧
      Conc cx ρ rest { aforget cx (clobberRegs (A.set 0 (.val (BitVec.ofNat 32 SPECIES_CHANSEY)))) w
        with pc := r } g' ram0 := by
  obtain ⟨lw, hlw, hb, rfl⟩ := retFrom_some hr
  have hp15 := pc_eq hc hpc
  have h14 := hc.regs 14 (by decide); rw [hlw] at h14; simp only [AV.Holds] at h14
  have hr0 := hc.regs 0 (by decide); rw [h0] at hr0; simp only [AV.Holds] at hr0
  have hr1 := hc.regs 1 (by decide); rw [h1] at hr1; simp only [AV.Holds] at hr1
  have hpcG : g.cpu.pc = BitVec.ofNat 32 sym_GetMonData2 := by
    show g.cpu.r 15 = _; rw [hp15, ← ha]; simp
  have hlr : (g.cpu.r 14).getLsbD 0 = true := by rw [h14]; exact hb
  obtain ⟨hpos, hwin⟩ := spWin_sound hs hc hw
  refine ⟨_, Reach.one ?_ (gbaStep_gmd cfg rom junk hpcG hr0 hr1 hlr), ?_⟩
  · simp [allowed, hpcG, sym_GetMonData2]
  · have h1' := conc_clob hc (junk g.calls) ((g.cpu.r 13).toNat - 0x200) (g.cpu.r 13).toNat
      (v := .val (BitVec.ofNat 32 SPECIES_CHANSEY)) (y := BitVec.ofNat 32 SPECIES_CHANSEY) rfl
    have h2 := aforget_conc hs h1' w
      (m := (clobber (junk g.calls) g.cpu ((g.cpu.r 13).toNat - 0x200) (g.cpu.r 13).toNat).ram)
      (fun x hx => clobber_window _ _ _ _ _ (fun hin => hwin x hx (by omega)))
    exact conc_ret h2 (r := .val (lw &&& ~~~1)) (pc := g.cpu.r 14 &&& ~~~1) (by simp [AV.Holds, h14])
      (ds := A.draws) (rs := g.draws) hc.draws (g.calls + 1)

/-- A state equal on `cpu` and `draws` is related the same way (`calls` is not
part of the relation). -/
theorem Conc.calls_irrel {A : AState} {c : State} {d : List Nat} {k k' : Nat}
    (h : Conc cx ρ rest A ⟨c, d, k⟩ ram0) : Conc cx ρ rest A ⟨c, d, k'⟩ ram0 :=
  ⟨h.regs, h.pc, h.n, h.z, h.c, h.v, h.cells, h.draws, h.frame⟩

theorem swi_sound (cfg : Cfg) (rom : Mem) (junk : Nat → Junk) (hs : Sat cx ρ)
    {A : AState} {g : GState} (hc : Conc cx ρ rest A g ram0) {pcw : W} (hpc : A.pc = .val pcw)
    (hnR : pcw.toNat ≠ sym_Random) (hnG : pcw.toNat ≠ sym_GetMonData2) (hal : allowed pcw = true)
    (hstep : stepHW cfg rom g.cpu = .swi 8 (g.cpu.set 15 (pcw + 2)))
    {x : W} (hx : A.regs 0 = .val x) :
    ∃ g', Reach cfg rom junk g 1 g' ∧
      Conc cx ρ rest (AState.next (aforget cx (clobberRegs (A.set 0 (.val (BitVec.ofNat 32
        (Nat.sqrt x.toNat))))) (.abs 0x03007E40 0x03008000)) pcw) g' ram0 := by
  have hp15 := pc_eq hc hpc
  have hr0 := hc.regs 0 (by decide); rw [hx] at hr0; simp only [AV.Holds] at hr0
  have hR : g.cpu.pc ≠ BitVec.ofNat 32 sym_Random := by
    intro e; apply hnR; show pcw.toNat = _; rw [← hp15]; exact congrArg BitVec.toNat e ▸ by simp [sym_Random]
  have hG : g.cpu.pc ≠ BitVec.ofNat 32 sym_GetMonData2 := by
    intro e; apply hnG; show pcw.toNat = _; rw [← hp15]; exact congrArg BitVec.toNat e ▸ by simp [sym_GetMonData2]
  have hg : gbaStep cfg rom junk g = .ok ⟨(clobber (junk g.calls) (g.cpu.set 15 (pcw + 2))
      0x03007E40 0x03008000).set 0 (BitVec.ofNat 32 (Nat.sqrt x.toNat)), g.draws, g.calls + 1⟩ := by
    simp only [gbaStep, hR, hG, ite_false, hstep]
    simp [State.set_r, hr0]
  refine ⟨_, Reach.one (by show allowed (g.cpu.r 15) = true; rw [hp15]; exact hal) hg, ?_⟩
  have h1 := conc_clob (conc_next hc pcw) (junk g.calls) 0x03007E40 0x03008000
    (v := .val (BitVec.ofNat 32 (Nat.sqrt x.toNat))) (y := BitVec.ofNat 32 (Nat.sqrt x.toNat)) rfl
  have h2 := aforget_conc hs h1 (.abs 0x03007E40 0x03008000)
    (m := (clobber (junk g.calls) (g.cpu.set 15 (pcw + 2)) 0x03007E40 0x03008000).ram)
    (fun y hy => by simp only [Win.Mem] at hy; exact clobber_window _ _ _ _ _ hy)
  exact Conc.calls_irrel h2

theorem spOK_conc (hs : Sat cx ρ) {A : AState} {g : GState} (hc : Conc cx ρ rest A g ram0)
    (h : spOK cx A = true) :
    (g.cpu.r 13).toNat % 4 = 0 ∧ 0x03007000 ≤ (g.cpu.r 13).toNat ∧ (g.cpu.r 13).toNat ≤ 0x03007E40 := by
  have h13 := hc.regs 13 (by decide)
  unfold spOK at h
  split at h
  · rename_i i k o hr
    simp only [decide_eq_true_eq] at h
    obtain ⟨rfl, hal, ho, h1, h2⟩ := h
    rw [hr] at h13; simp only [AV.Holds] at h13
    have hl := (hs i).1; have hh := (hs i).2.1; have ha := (hs i).2.2.1
    have hsp : ((g.cpu.r 13).toNat : Int) = (ρ i).toNat + o.toInt := by
      rw [h13]
      have e : (1 : W) * ρ i + o = ρ i + BitVec.ofInt 32 o.toInt := by simp
      rw [e]; exact toNat_ofInt_add _ _ (by omega) (by omega)
    have h4 : (ρ i).toNat % 4 = 0 := Nat.mod_eq_zero_of_dvd
      (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hal) (Nat.dvd_of_mod_eq_zero ha))
    omega
  · simp at h

theorem contractResult_some (hs : Sat cx ρ) {A : AState} {g : GState} (hc : Conc cx ρ rest A g ram0)
    {a : Nat} {res : W} (h : contractResult cx A a = some res) :
    spOK cx A = true ∧
      ((a = umodEntry ∧ ∃ x m : Nat, g.cpu.r 0 = BitVec.ofNat 32 x ∧ x < 65536 ∧
          g.cpu.r 1 = BitVec.ofNat 32 m ∧ (m = 5 ∨ m = 100) ∧ res = BitVec.ofNat 32 (x % m)) ∨
       (a = divEntry ∧ ∃ ka M : W, cx.divA.contains ka.toNat = true ∧ 1 ≤ M.toNat ∧ M.toNat ≤ 65535 ∧
          g.cpu.r 0 = ka * M ∧ g.cpu.r 1 = 3 * M ∧ res = BitVec.ofNat 32 (ka.toNat / 3))) := by
  have h0 := hc.regs 0 (by decide)
  have h1 := hc.regs 1 (by decide)
  unfold contractResult at h
  split at h
  · simp at h
  rename_i hsp
  refine ⟨by simpa using hsp, ?_⟩
  split at h
  · rename_i ha
    left; refine ⟨ha, ?_⟩
    split at h
    · rename_i d k o m hr0 hr1
      split at h
      · rename_i m' r hres
        split at h
        · rename_i hcond
          obtain ⟨rfl, rfl, rfl, hm, hhi⟩ := hcond
          simp only [Option.some.injEq] at h; subst h
          rw [hr0] at h0; rw [hr1] at h1; simp only [AV.Holds] at h0 h1
          have hsat := hs d
          have hx : (ρ d).toNat < 65536 := by have := hsat.2.1; omega
          have hk : (ρ d).toNat % m.toNat = r := hsat.2.2.2.1 _ _ hres
          refine ⟨(ρ d).toNat, m.toNat, by rw [h0]; simp, hx, by rw [h1]; simp, hm, by rw [hk]⟩
        · simp at h
      · simp at h
    · simp at h
  · split at h
    · rename_i ha
      right; refine ⟨ha, ?_⟩
      split at h
      · rename_i i ka o j k3 o2 hr0 hr1
        split at h
        · rename_i hcond
          obtain ⟨rfl, rfl, rfl, rfl, hdiv, hlo, hhi⟩ := hcond
          simp only [Option.some.injEq] at h; subst h
          rw [hr0] at h0; rw [hr1] at h1; simp only [AV.Holds] at h0 h1
          have := (hs i).1; have := (hs i).2.1
          exact ⟨ka, ρ i, hdiv, by omega, by omega, by rw [h0]; simp, by rw [h1]; simp, rfl⟩
        · simp at h
      · simp at h
    · simp at h

theorem contract_sound (cfg : Cfg) (rom : Mem) (junk : Nat → Junk) (hs : Sat cx ρ)
    (hC : ContractsOK cfg rom junk cx.divA)
    {A : AState} {g : GState} (hc : Conc cx ρ rest A g ram0) {pcw : W} (hpc : A.pc = .val pcw)
    {res : W} (hres : contractResult cx A pcw.toNat = some res)
    {r : AV} (hr : retFrom A = some r) {w : Win} (hw : spWin cx A (-4) 0 = some w) :
    ∃ n ≤ contractSteps, ∃ g', Reach cfg rom junk g n g' ∧
      Conc cx ρ rest { aforget cx (clobberRegs (A.set 0 (.val res))) w with pc := r } g' ram0 := by
  obtain ⟨lw, hlw, hb, rfl⟩ := retFrom_some hr
  have hp15 := pc_eq hc hpc
  have h14 := hc.regs 14 (by decide); rw [hlw] at h14; simp only [AV.Holds] at h14
  obtain ⟨hsp, hcases⟩ := contractResult_some hs hc hres
  obtain ⟨hal, hlo, hhi⟩ := spOK_conc hs hc hsp
  have hpre : ∀ e, pcw.toNat = e → e < 2 ^ 32 → CallPre g e := by
    intro e he hlt
    refine ⟨?_, by rw [h14]; exact hb, hal, hlo, hhi⟩
    show g.cpu.r 15 = _; rw [hp15, ← he]; simp
  have hpost : ∃ n ≤ contractSteps, ∃ g', Reach cfg rom junk g n g' ∧ CallPost g g' res := by
    rcases hcases with ⟨ha, x, m, hx0, hx, hm1, hm, hr⟩ | ⟨ha, ka, M, hd, hM1, hM2, h0, h1, hr⟩
    · rw [hr]; exact hC.1 g x m (hpre _ ha (by simp [umodEntry, sym_lib_umodsi3])) hx0 hx hm1 hm
    · rw [hr]; exact hC.2 g ka M (hpre _ ha (by simp [divEntry, sym_lib_divsi3])) hd hM1 hM2 h0 h1
  obtain ⟨n, hn, g', hR, hp0, hp15', hp411, hp13, hp14, hpram, hpd⟩ := hpost
  obtain ⟨-, hwin⟩ := spWin_sound hs hc hw
  refine ⟨n, hn, g', hR, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j hj
    simp only [aforget, clobberRegs, AState.noFlags, AState.set_regs]
    by_cases h0 : j = 0
    · subst h0; simp [AV.Holds, hp0]
    · by_cases h1 : j = 1 <;> by_cases h2 : j = 2 <;> by_cases h3 : j = 3 <;> by_cases h12 : j = 12 <;>
        simp only [h0, h1, h2, h3, h12, ite_true, ite_false, holds_top]
      all_goals first
        | trivial
        | (have hr' := hc.regs j hj
           by_cases h13 : j = 13
           · subst h13; rw [hp13]; exact hr'
           by_cases h14' : j = 14
           · subst h14'; rw [hp14]; exact hr'
           have : 4 ≤ j.val ∧ j.val ≤ 11 := by
             have := j.isLt
             have e0 : j.val ≠ 0 := fun e => h0 (Fin.ext e)
             have e1 : j.val ≠ 1 := fun e => h1 (Fin.ext e)
             have e2 : j.val ≠ 2 := fun e => h2 (Fin.ext e)
             have e3 : j.val ≠ 3 := fun e => h3 (Fin.ext e)
             have e12 : j.val ≠ 12 := fun e => h12 (Fin.ext e)
             have e13 : j.val ≠ 13 := fun e => h13 (Fin.ext e)
             have e14 : j.val ≠ 14 := fun e => h14' (Fin.ext e)
             have e15 : j.val ≠ 15 := fun e => hj (Fin.ext e)
             omega
           rw [hp411 j this.1 this.2]; exact hr')
  · simp [AV.Holds, hp15', h14]
  · intro b hb; simp [aforget, clobberRegs, AState.noFlags] at hb
  · intro b hb; simp [aforget, clobberRegs, AState.noFlags] at hb
  · intro b hb; simp [aforget, clobberRegs, AState.noFlags] at hb
  · intro b hb; simp [aforget, clobberRegs, AState.noFlags] at hb
  · intro c hcm
    simp only [aforget, clobberRegs_cells, List.mem_filter] at hcm
    obtain ⟨hcm, hd⟩ := hcm
    obtain ⟨hok', hsz', hval⟩ := hc.cells c hcm
    refine ⟨hok', hsz', ?_⟩
    rw [cell_unchanged hs hok' hsz' (m := g.cpu.ram) (m' := g'.cpu.ram)]
    · exact hval
    · intro x hx1 hx2
      apply hpram
      intro hin
      have := disjWin_conc hs hd (x := x)
        (Classical.byContradiction fun hnot => hwin x hnot (by omega))
      omega
  · simp only [aforget, clobberRegs_draws]; rw [hpd]; exact hc.draws
  · intro a ha
    simp only [aforget, clobberRegs_ws, List.mem_append, List.mem_singleton] at ha
    rw [hpram a (fun hin => hwin a (fun hm => ha w (Or.inr rfl) hm) (by omega))]
    exact hc.frame a fun w' hw' => ha w' (Or.inl hw')

end

end SafariRom.Sym
