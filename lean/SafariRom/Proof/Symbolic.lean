import SafariRom.Proof.Values

/-!
# The symbolic rules for non-memory instructions are sound
-/

set_option linter.unusedSimpArgs false

namespace SafariRom.Sym

open Thumb Gba

section
variable {cx : ExCtx} {ρ : Nat → W} {rest : List Nat} {A : AState} {g : GState} {ram0 : Mem}

@[simp] theorem AState.set_regs (A : AState) (i j : Fin 16) (v : AV) :
    (A.set i v).regs j = if j = i then v else A.regs j := rfl

/-- A result that changes one register and steps on, flags given. -/
theorem conc_reg (hc : Conc cx ρ rest A g ram0) {pcw : W} (hp15 : g.cpu.r 15 = pcw)
    {rd : Fin 16} {X : AV} {t : State}
    (ht_rd : rd ≠ 15 → X.Holds ρ (t.r rd))
    (ht_other : ∀ j, j ≠ rd → j ≠ 15 → t.r j = g.cpu.r j) (hram : t.ram = g.cpu.ram)
    {B : AState} (hB : B.regs = (A.set rd X).regs) (hBpc : B.pc = .val (pcw + 2))
    (hBc : B.cells = A.cells) (hBw : B.ws = A.ws) (hBd : B.draws = A.draws)
    (hn : ∀ b, B.n = some b → t.n = b) (hz : ∀ b, B.z = some b → t.z = b)
    (hcf : ∀ b, B.c = some b → t.c = b) (hv : ∀ b, B.v = some b → t.v = b) :
    Conc cx ρ rest B ⟨t.set 15 (g.cpu.pc + 2), g.draws, g.calls⟩ ram0 := by
  refine ⟨?_, ?_, hn, hz, hcf, hv, ?_, ?_, ?_⟩
  · intro j hj
    simp only [hB, AState.set_regs, State.set_r, hj, ite_false]
    split
    · subst_vars; exact ht_rd hj
    · rename_i hjr; rw [ht_other j hjr hj]; exact hc.regs j hj
  · simp [hBpc, AV.Holds, State.pc, hp15]
  · intro c hcm; rw [hBc] at hcm; simp only [State.set_ram, hram]; exact hc.cells c hcm
  · rw [hBd]; exact hc.draws
  · intro a ha; rw [hBw] at ha; simp only [State.set_ram, hram]; exact hc.frame a ha

theorem maskZero_sound {cx : ExCtx} {ρ : Nat → W} (hs : Sat cx ρ) {m : W} {x : AV} {y : W}
    (h : maskZero cx m x = true) (hx : x.Holds ρ y) : m &&& y = 0 := by
  cases x with
  | lin j k o =>
    simp only [maskZero, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl, hm⟩ := h
    simp only [AV.Holds] at hx; subst hx
    have := (hs j).2.2.2.2
    have e : (1 : W) * ρ j + 0 = ρ j := by simp
    rw [e]; exact (and_zero_of_mask m (ρ j) _ hm this).1
  | _ => simp [maskZero] at h

theorem andZero_sound {cx : ExCtx} {ρ : Nat → W} (hs : Sat cx ρ) {a b : AV} {x y : W}
    (h : andZero cx a b = true) (ha : a.Holds ρ x) (hb : b.Holds ρ y) : x &&& y = 0 := by
  unfold andZero at h
  split at h
  · rename_i m z
    simp only [AV.Holds] at ha; subst ha; exact maskZero_sound hs h hb
  · rename_i z m hnv
    simp only [AV.Holds] at hb; subst hb
    rw [BitVec.and_comm]; exact maskZero_sound hs h ha
  · simp at h

/-! Equations of `exec` for the instructions with symbolic rules. -/

theorem exec_shiftImm (cfg : Cfg) (rom : Mem) (s : State) (op : Shift) (rd rs : Fin 16) (n : Nat) :
    exec cfg rom s (.shiftImm op rd rs n) =
      .ok ({ (s.set rd (shiftC op (s.rv rs) (immAmount op n) s.c).1).setNZ
              (shiftC op (s.rv rs) (immAmount op n) s.c).1 with
            c := (shiftC op (s.rv rs) (immAmount op n) s.c).2 }.set 15 (s.pc + 2)) := rfl

theorem exec_addSub (cfg : Cfg) (rom : Mem) (s : State) (sub : Bool) (rd rs : Fin 16) (op2 : Off) :
    exec cfg rom s (.addSub sub rd rs op2) =
      .ok (((s.set rd (if sub then awc (s.rv rs) (~~~(offVal s op2)) true
              else awc (s.rv rs) (offVal s op2) false).1).setNZCV
            (if sub then awc (s.rv rs) (~~~(offVal s op2)) true else awc (s.rv rs) (offVal s op2) false).1
            (if sub then awc (s.rv rs) (~~~(offVal s op2)) true else awc (s.rv rs) (offVal s op2) false).2.1
            (if sub then awc (s.rv rs) (~~~(offVal s op2)) true else awc (s.rv rs) (offVal s op2) false).2.2
          ).set 15 (s.pc + 2)) := by
  cases sub <;> rfl

theorem exec_cmpImm (cfg : Cfg) (rom : Mem) (s : State) (rd : Fin 16) (imm : Nat) :
    exec cfg rom s (.imm8 1 rd imm) =
      .ok ((s.setNZCV (awc (s.rv rd) (~~~(BitVec.ofNat 32 imm)) true).1
        (awc (s.rv rd) (~~~(BitVec.ofNat 32 imm)) true).2.1
        (awc (s.rv rd) (~~~(BitVec.ofNat 32 imm)) true).2.2).set 15 (s.pc + 2)) := rfl

theorem exec_addImm (cfg : Cfg) (rom : Mem) (s : State) (rd : Fin 16) (imm : Nat) :
    exec cfg rom s (.imm8 2 rd imm) =
      .ok (((s.set rd (awc (s.rv rd) (BitVec.ofNat 32 imm) false).1).setNZCV
        (awc (s.rv rd) (BitVec.ofNat 32 imm) false).1
        (awc (s.rv rd) (BitVec.ofNat 32 imm) false).2.1
        (awc (s.rv rd) (BitVec.ofNat 32 imm) false).2.2).set 15 (s.pc + 2)) := rfl

theorem exec_subImm (cfg : Cfg) (rom : Mem) (s : State) (rd : Fin 16) (imm : Nat) :
    exec cfg rom s (.imm8 3 rd imm) =
      .ok (((s.set rd (awc (s.rv rd) (~~~(BitVec.ofNat 32 imm)) true).1).setNZCV
        (awc (s.rv rd) (~~~(BitVec.ofNat 32 imm)) true).1
        (awc (s.rv rd) (~~~(BitVec.ofNat 32 imm)) true).2.1
        (awc (s.rv rd) (~~~(BitVec.ofNat 32 imm)) true).2.2).set 15 (s.pc + 2)) := rfl

theorem exec_cmp (cfg : Cfg) (rom : Mem) (s : State) (rd rs : Fin 16) :
    exec cfg rom s (.alu .cmp rd rs) =
      .ok ((s.setNZCV (awc (s.rv rd) (~~~(s.rv rs)) true).1 (awc (s.rv rd) (~~~(s.rv rs)) true).2.1
        (awc (s.rv rd) (~~~(s.rv rs)) true).2.2).set 15 (s.pc + 2)) := rfl

theorem exec_mul (cfg : Cfg) (rom : Mem) (s : State) (rd rs : Fin 16) :
    exec cfg rom s (.alu .mul rd rs) =
      .ok ({ (s.set rd (s.rv rd * s.rv rs)).setNZ (s.rv rd * s.rv rs) with
          c := cfg.mulC (s.rv rd) (s.rv rs) s.c }.set 15 (s.pc + 2)) := rfl

theorem exec_and (cfg : Cfg) (rom : Mem) (s : State) (rd rs : Fin 16) :
    exec cfg rom s (.alu .and rd rs) =
      .ok (((s.set rd (s.rv rd &&& s.rv rs)).setNZ (s.rv rd &&& s.rv rs)).set 15 (s.pc + 2)) := rfl

theorem exec_addrSp (cfg : Cfg) (rom : Mem) (s : State) (rd : Fin 16) (off : Nat) :
    exec cfg rom s (.addr true rd off) =
      .ok ((s.set rd (s.r 13 + BitVec.ofNat 32 off)).set 15 (s.pc + 2)) := rfl

theorem exec_addSp (cfg : Cfg) (rom : Mem) (s : State) (neg : Bool) (off : Nat) :
    exec cfg rom s (.addSp neg off) =
      .ok ((s.set 13 (if neg then s.r 13 - BitVec.ofNat 32 off else s.r 13 + BitVec.ofNat 32 off)).set
        15 (s.pc + 2)) := rfl

theorem exec_hiAdd (cfg : Cfg) (rom : Mem) (s : State) (rd rs : Fin 16) (h : rd ≠ 15) :
    exec cfg rom s (.hiAdd rd rs) = .ok ((s.set rd (s.rv rd + s.rv rs)).set 15 (s.pc + 2)) := by
  simp [exec, h]

theorem exec_hiMov (cfg : Cfg) (rom : Mem) (s : State) (rd rs : Fin 16) (h : rd ≠ 15) :
    exec cfg rom s (.hiMov rd rs) = .ok ((s.set rd (s.rv rs)).set 15 (s.pc + 2)) := by
  simp [exec, h]

theorem symbolicStep_sound (cfg : Cfg) (rom : Mem) (hs : Sat cx ρ) (hc : Conc cx ρ rest A g ram0)
    {pcw : W} (hpc : A.pc = .val pcw) {i : Instr} (hi : nonMem i = true) {B : AState}
    (h : symbolicStep cx A pcw i = some B) :
    ∃ s', exec cfg rom g.cpu i = .ok s' ∧ Conc cx ρ rest B ⟨s', g.draws, g.calls⟩ ram0 := by
  have hp15 := pc_eq hc hpc
  have hget := get_holds hc hpc
  -- the fallback: every written register unknown
  have fallback : branchy i = false →
      ∃ s', exec cfg rom g.cpu i = .ok s' ∧
        Conc cx ρ rest (AState.next ((regsWritten i).foldl (fun B j => B.set j .top) A).noFlags pcw)
          ⟨s', g.draws, g.calls⟩ ram0 := by
    intro hb
    obtain ⟨s', hs', hpc'⟩ := exec_next cfg rom g.cpu i hi hb
    obtain ⟨hfr, hram⟩ := exec_frame cfg rom g.cpu s' i hi hs'
    obtain ⟨-, -, -, -, -, hcells, hws, hdraws⟩ := foldl_set_other (regsWritten i) (fun _ => AV.top) A
    refine ⟨s', hs', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro j hj
      simp only [AState.next, AState.noFlags, foldl_set_regs]
      split
      · trivial
      · rename_i hjW; rw [hfr j hjW hj]; exact hc.regs j hj
    · simp [AState.next, AV.Holds, hpc', hp15]
    · intro b hb; simp [AState.next, AState.noFlags] at hb
    · intro b hb; simp [AState.next, AState.noFlags] at hb
    · intro b hb; simp [AState.next, AState.noFlags] at hb
    · intro b hb; simp [AState.next, AState.noFlags] at hb
    · intro c hcm; simp only [AState.next, AState.noFlags, hcells] at hcm
      rw [hram]; exact hc.cells c hcm
    · simp only [AState.next, AState.noFlags, hdraws]; exact hc.draws
    · intro a ha; simp only [AState.next, AState.noFlags, hws] at ha
      rw [hram]; exact hc.frame a ha
  -- a register rule with all flags unknown
  have regRule : ∀ {rd : Fin 16} {X : AV} {t : State}, (rd ≠ 15 → X.Holds ρ (t.r rd)) →
      (∀ j, j ≠ rd → j ≠ 15 → t.r j = g.cpu.r j) → t.ram = g.cpu.ram →
      Conc cx ρ rest (((A.set rd X).noFlags).next pcw) ⟨t.set 15 (g.cpu.pc + 2), g.draws, g.calls⟩ ram0 := by
    intro rd X t h1 h2 h3
    refine conc_reg hc hp15 h1 h2 h3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first | rfl | (intro b hb; simp [AState.noFlags, AState.next] at hb)
  -- a register rule keeping the flags
  have regKeep : ∀ {rd : Fin 16} {X : AV} {t : State}, (rd ≠ 15 → X.Holds ρ (t.r rd)) →
      (∀ j, j ≠ rd → j ≠ 15 → t.r j = g.cpu.r j) → t.ram = g.cpu.ram →
      t.n = g.cpu.n → t.z = g.cpu.z → t.c = g.cpu.c → t.v = g.cpu.v →
      Conc cx ρ rest ((A.set rd X).next pcw) ⟨t.set 15 (g.cpu.pc + 2), g.draws, g.calls⟩ ram0 := by
    intro rd X t h1 h2 h3 hn hz hcc hv
    refine conc_reg hc hp15 h1 h2 h3 rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_
    · intro b hb; rw [hn]; exact hc.n b hb
    · intro b hb; rw [hz]; exact hc.z b hb
    · intro b hb; rw [hcc]; exact hc.c b hb
    · intro b hb; rw [hv]; exact hc.v b hb
  -- a flags-only rule
  have flagRule : ∀ {fn fz fc fv : Option Bool} {t : State},
      (∀ j, j ≠ 15 → t.r j = g.cpu.r j) → t.ram = g.cpu.ram →
      (∀ b, fn = some b → t.n = b) → (∀ b, fz = some b → t.z = b) →
      (∀ b, fc = some b → t.c = b) → (∀ b, fv = some b → t.v = b) →
      Conc cx ρ rest ({ A with n := fn, z := fz, c := fc, v := fv }.next pcw)
        ⟨t.set 15 (g.cpu.pc + 2), g.draws, g.calls⟩ ram0 := by
    intro fn fz fc fv t h2 h3 hn hz hcc hv
    refine ⟨?_, by simp [AState.next, AV.Holds, State.pc, hp15], hn, hz, hcc, hv, ?_, hc.draws, ?_⟩
    · intro j hj; simp only [AState.next, State.set_r, hj, ite_false, h2 j hj]; exact hc.regs j hj
    · intro c hcm; simp only [State.set_ram, h3]; exact hc.cells c hcm
    · intro a ha; simp only [State.set_ram, h3]; exact hc.frame a ha
  cases i with
  | shiftImm op rd rs n =>
    cases op with
    | lsl =>
      simp only [symbolicStep, Option.some.injEq] at h; subst h
      rw [exec_shiftImm]
      refine ⟨_, rfl, regRule (fun _ => ?_) (fun j hj _ => by simp [hj]) rfl⟩
      simp only [State.set_r, State.setNZ_r, ite_true]
      rw [shiftC_lsl_fst, immAmount_lsl]; exact holds_avShl n (hget rs)
    | lsr =>
      simp only [symbolicStep, Option.some.injEq] at h; subst h
      rw [exec_shiftImm]
      refine ⟨_, rfl, regRule (fun _ => ?_) (fun j hj _ => by simp [hj]) rfl⟩
      simp only [State.set_r, State.setNZ_r, ite_true]
      split
      · trivial
      · rename_i hn
        rw [immAmount_lsr n (by omega), shiftC_lsr_fst _ _ _ (by omega) (by omega)]
        exact holds_avShr hs n (by omega) (hget rs)
    | _ => simp only [symbolicStep, branchy] at h; simp at h; subst h; exact fallback rfl
  | addSub sub rd rs op2 =>
    simp only [symbolicStep, Option.some.injEq] at h; subst h
    have hoff : (offAV A op2).Holds ρ (offVal g.cpu op2) := by
      cases op2 with
      | reg ro => exact hget ro
      | imm n => simp [offAV, offVal, AV.Holds]
    rw [exec_addSub]
    refine ⟨_, rfl, regRule (fun _ => ?_) (fun j hj _ => by simp [hj]) rfl⟩
    simp only [State.set_r, State.setNZCV_r, ite_true]
    cases sub
    · simp only [Bool.false_eq_true, ite_false]; rw [awc_add]; exact holds_avAdd (hget rs) hoff
    · simp only [ite_true]; rw [awc_sub]; exact holds_avSub (hget rs) hoff
  | imm8 op rd imm =>
    rcases op with _ | _ | _ | _ | op
    · simp only [symbolicStep, branchy] at h; simp at h; subst h; exact fallback rfl
    · simp only [symbolicStep, Option.some.injEq] at h; subst h
      obtain ⟨h1, h2, h3, h4⟩ := cmpFlags_sound hs (hget rd)
        (show (AV.val (BitVec.ofNat 32 imm)).Holds ρ (BitVec.ofNat 32 imm) from rfl)
      rw [exec_cmpImm]
      exact ⟨_, rfl, flagRule (fun j hj => by simp) rfl h1 h2 h3 h4⟩
    · simp only [symbolicStep, Option.some.injEq] at h; subst h
      rw [exec_addImm]
      refine ⟨_, rfl, regRule (fun _ => ?_) (fun j hj _ => by simp [hj]) rfl⟩
      simp only [State.set_r, State.setNZCV_r, ite_true]; rw [awc_add]
      exact holds_avAdd (hget rd) rfl
    · simp only [symbolicStep, Option.some.injEq] at h; subst h
      rw [exec_subImm]
      refine ⟨_, rfl, regRule (fun _ => ?_) (fun j hj _ => by simp [hj]) rfl⟩
      simp only [State.set_r, State.setNZCV_r, ite_true]; rw [awc_sub]
      exact holds_avSub (hget rd) rfl
    · simp only [symbolicStep, branchy] at h; simp at h; subst h; exact fallback rfl
  | alu op rd rs =>
    cases op with
    | cmp =>
      simp only [symbolicStep, Option.some.injEq] at h; subst h
      obtain ⟨h1, h2, h3, h4⟩ := cmpFlags_sound hs (hget rd) (hget rs)
      rw [exec_cmp]
      exact ⟨_, rfl, flagRule (fun j hj => by simp) rfl h1 h2 h3 h4⟩
    | mul =>
      simp only [symbolicStep, Option.some.injEq] at h; subst h
      rw [exec_mul]
      refine ⟨_, rfl, regRule (fun _ => ?_) (fun j hj _ => by simp [hj]) rfl⟩
      simp only [State.set_r, State.setNZ_r, ite_true]; exact holds_avMul (hget rd) (hget rs)
    | and =>
      simp only [symbolicStep] at h
      split at h
      · rename_i hzero
        simp only [Option.some.injEq] at h; subst h
        have h0 : g.cpu.rv rd &&& g.cpu.rv rs = 0 := andZero_sound hs hzero (hget rd) (hget rs)
        rw [exec_and]
        refine ⟨_, rfl, ?_⟩
        refine conc_reg hc hp15 (rd := rd) (X := .val 0)
          (t := (g.cpu.set rd (g.cpu.rv rd &&& g.cpu.rv rs)).setNZ (g.cpu.rv rd &&& g.cpu.rv rs))
          (fun _ => by simp only [State.set_r, State.setNZ_r, ite_true, AV.Holds]; exact h0)
          (fun j hj _ => by simp [hj]) rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_
        · intro b hb; simp [AState.next] at hb; subst hb; simp [h0]
        · intro b hb; simp [AState.next] at hb; subst hb; simp [h0]
        · intro b hb; exact hc.c b hb
        · intro b hb; exact hc.v b hb
      · simp only [Option.some.injEq] at h; subst h
        rw [exec_and]
        exact ⟨_, rfl, regRule (fun _ => trivial) (fun j hj _ => by simp [hj]) rfl⟩
    | _ => simp only [symbolicStep, branchy] at h; simp at h; subst h; exact fallback rfl
  | hiAdd rd rs =>
    simp only [symbolicStep] at h
    split at h
    · simp at h
    · rename_i hrd
      simp only [Option.some.injEq] at h; subst h
      rw [exec_hiAdd _ _ _ _ _ hrd]
      refine ⟨_, rfl, regKeep (fun _ => ?_) (fun j hj _ => by simp [hj]) rfl rfl rfl rfl rfl⟩
      simp only [State.set_r, ite_true]; exact holds_avAdd (hget rd) (hget rs)
  | hiMov rd rs =>
    simp only [symbolicStep] at h
    split at h
    · rename_i hrd; subst hrd
      split at h
      · rename_i j hj
        split at h
        · rename_i hcond
          simp only [Option.some.injEq] at h; subst h
          have hx := hget rs; rw [hj] at hx; simp only [AV.Holds] at hx
          have heven : (ρ j).toNat % 2 = 0 := by
            have h1 := (hs j).2.2.1; have h2 := hcond.2
            exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h2) (Nat.dvd_of_mod_eq_zero h1))
          refine ⟨_, by simp [exec]; rfl, ?_⟩
          refine ⟨?_, ?_, hc.n, hc.z, hc.c, hc.v, hc.cells, hc.draws, hc.frame⟩
          · intro k hk; simp only [State.set_r, hk, ite_false]; exact hc.regs k hk
          · have e := even_add_one_and _ heven
            simp only [State.set_r, ite_true, AV.Holds, hx]
            simp at e ⊢; exact e
        · simp at h
      · simp at h
    · rename_i hrd
      simp only [Option.some.injEq] at h; subst h
      rw [exec_hiMov _ _ _ _ _ hrd]
      refine ⟨_, rfl, regKeep (fun _ => ?_) (fun j hj _ => by simp [hj]) rfl rfl rfl rfl rfl⟩
      simp only [State.set_r, ite_true]; exact hget rs
  | bx rs =>
    simp only [symbolicStep] at h
    split at h
    · rename_i j hj
      split at h
      · rename_i hcond
        simp only [Option.some.injEq] at h; subst h
        have hx := hget rs; rw [hj] at hx; simp only [AV.Holds] at hx
        have heven : (ρ j).toNat % 2 = 0 := by
          have h1 := (hs j).2.2.1; have h2 := hcond.2
          exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h2) (Nat.dvd_of_mod_eq_zero h1))
        have hb := even_add_one_lsb _ heven
        have e := even_add_one_and _ heven
        simp at hb e
        refine ⟨_, by simp [exec, hx, hb]; rfl, ?_⟩
        refine ⟨?_, ?_, hc.n, hc.z, hc.c, hc.v, hc.cells, hc.draws, hc.frame⟩
        · intro k hk; simp only [State.set_r, hk, ite_false]; exact hc.regs k hk
        · simp only [State.set_r, ite_true, AV.Holds]
          simp [e]
      · simp at h
    · simp at h
  | addr sp rd off =>
    cases sp with
    | true =>
      simp only [symbolicStep, Option.some.injEq] at h; subst h
      rw [exec_addrSp]
      refine ⟨_, rfl, regKeep (fun _ => ?_) (fun j hj _ => by simp [hj]) rfl rfl rfl rfl rfl⟩
      simp only [State.set_r, ite_true]
      have := hget 13; simp only [State.rv] at this
      exact holds_avAdd this rfl
    | false => simp only [symbolicStep, branchy] at h; simp at h; subst h; exact fallback rfl
  | addSp neg off =>
    simp only [symbolicStep, Option.some.injEq] at h; subst h
    have h13 := hget 13; simp only [State.rv] at h13
    rw [exec_addSp]
    refine ⟨_, rfl, regKeep (fun _ => ?_) (fun j hj _ => by simp [hj]) rfl rfl rfl rfl rfl⟩
    simp only [State.set_r, ite_true]
    cases neg
    · simp only [Bool.false_eq_true, ite_false]; exact holds_avAdd h13 rfl
    · simp only [ite_true]; exact holds_avSub h13 rfl
  | _ =>
    simp only [symbolicStep] at h
    split at h
    · simp at h
    · rename_i hb
      simp only [Option.some.injEq] at h; subst h
      exact fallback (by simpa using hb)

end

end SafariRom.Sym
