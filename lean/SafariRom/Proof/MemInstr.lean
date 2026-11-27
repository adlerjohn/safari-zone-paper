import SafariRom.Proof.Symbolic

/-!
# The memory instructions are sound
-/

set_option linter.unusedSimpArgs false

namespace SafariRom.Sym

open Thumb Gba

section
variable {cx : ExCtx} {ρ : Nat → W} {rest : List Nat} {ram0 : Mem}

theorem conc_set {A : AState} {g : GState} (hc : Conc cx ρ rest A g ram0) {j : Fin 16} (hj : j ≠ 15)
    {v : AV} {y : W} (hv : v.Holds ρ y) :
    Conc cx ρ rest (A.set j v) ⟨g.cpu.set j y, g.draws, g.calls⟩ ram0 := by
  refine ⟨?_, ?_, hc.n, hc.z, hc.c, hc.v, hc.cells, hc.draws, hc.frame⟩
  · intro k hk
    simp only [AState.set_regs, State.set_r]
    split
    · exact hv
    · exact hc.regs k hk
  · simp only [AState.set, State.set_r, Ne.symm hj, ite_false]; exact hc.pc

theorem conc_next {A : AState} {g : GState} (hc : Conc cx ρ rest A g ram0) (pcw : W) :
    Conc cx ρ rest (A.next pcw) ⟨g.cpu.set 15 (pcw + 2), g.draws, g.calls⟩ ram0 := by
  refine ⟨?_, by simp [AState.next, AV.Holds], hc.n, hc.z, hc.c, hc.v, hc.cells, hc.draws, hc.frame⟩
  intro k hk
  simp only [AState.next, State.set_r, hk, ite_false]; exact hc.regs k hk

theorem exec_ldrLit (cfg : Cfg) (rom : Mem) (s : State) (rd : Fin 16) (off : Nat) :
    exec cfg rom s (.ldrLit rd off) =
      match loadV s rom .w (((s.pc + 4) &&& ~~~3) + BitVec.ofNat 32 off) with
      | some v => .ok ((s.set rd v).set 15 (s.pc + 2))
      | none => .fault (.abort s.pc (((s.pc + 4) &&& ~~~3) + BitVec.ofNat 32 off)) := rfl

theorem exec_load (cfg : Cfg) (rom : Mem) (s : State) (k : Ld) (rd rb : Fin 16) (off : Off) :
    exec cfg rom s (.load k rd rb off) =
      match loadV s rom k (s.rv rb + offVal s off) with
      | some v => .ok ((s.set rd v).set 15 (s.pc + 2))
      | none => .fault (.abort s.pc (s.rv rb + offVal s off)) := rfl

theorem exec_store (cfg : Cfg) (rom : Mem) (s : State) (k : St) (rd rb : Fin 16) (off : Off) :
    exec cfg rom s (.store k rd rb off) =
      match storeV s k (s.rv rb + offVal s off) (s.rv rd) with
      | some m => .ok ({ s with ram := m }.set 15 (s.pc + 2))
      | none => .fault (.abort s.pc (s.rv rb + offVal s off)) := rfl

theorem offAV_holds {A : AState} {g : GState} (hc : Conc cx ρ rest A g ram0) {pcw : W}
    (hpc : A.pc = .val pcw) (off : Off) : (offAV A off).Holds ρ (offVal g.cpu off) := by
  cases off with
  | reg ro => exact get_holds hc hpc ro
  | imm n => simp [offAV, offVal, AV.Holds]

/-- Loading through `loadV` once the abstract load succeeded. -/
theorem loadV_of_aload (hs : Sat cx ρ) (hrom : RomOK cx rom) {A : AState} {g : GState}
    (hc : Conc cx ρ rest A g ram0) {k : Ld} (hk : k ≠ .sh) {av v : AV} {x : W}
    (h : aload cx A av (ldSz k) = some v) (hx : av.Holds ρ x) :
    ∃ y, loadV g.cpu rom k x = some y ∧ (ldExt k v).Holds ρ y := by
  have hsz : sizeOK (ldSz k) := by cases k <;> simp [ldSz, sizeOK] at hk ⊢
  obtain ⟨hal, m, hm, hv⟩ := aload_sound hs hrom hc hsz h hx
  cases k with
  | w => exact ⟨_, by rw [loadV_w hal, hm]; rfl, hv⟩
  | h => exact ⟨_, by rw [loadV_h hal, hm]; rfl, hv⟩
  | b => exact ⟨_, by rw [loadV_b, hm]; rfl, hv⟩
  | sb =>
    refine ⟨_, by rw [loadV_sb, hm]; rfl, ?_⟩
    cases v with
    | val w => simp only [AV.Holds, ldSz] at hv; simp only [ldExt, AV.Holds]; rw [hv]
    | _ => trivial
  | sh => exact absurd rfl hk

@[simp] theorem AState.set_pc (A : AState) (i : Fin 16) (v : AV) : (A.set i v).pc = A.pc := rfl
@[simp] theorem AState.set_n (A : AState) (i : Fin 16) (v : AV) : (A.set i v).n = A.n := rfl
@[simp] theorem AState.set_z (A : AState) (i : Fin 16) (v : AV) : (A.set i v).z = A.z := rfl
@[simp] theorem AState.set_c (A : AState) (i : Fin 16) (v : AV) : (A.set i v).c = A.c := rfl
@[simp] theorem AState.set_v (A : AState) (i : Fin 16) (v : AV) : (A.set i v).v = A.v := rfl
@[simp] theorem AState.set_cells (A : AState) (i : Fin 16) (v : AV) : (A.set i v).cells = A.cells := rfl
@[simp] theorem AState.set_ws (A : AState) (i : Fin 16) (v : AV) : (A.set i v).ws = A.ws := rfl
@[simp] theorem AState.set_draws (A : AState) (i : Fin 16) (v : AV) : (A.set i v).draws = A.draws := rfl
@[simp] theorem AState.next_regs (A : AState) (a : W) : (A.next a).regs = A.regs := rfl
@[simp] theorem AState.next_n (A : AState) (a : W) : (A.next a).n = A.n := rfl
@[simp] theorem AState.next_z (A : AState) (a : W) : (A.next a).z = A.z := rfl
@[simp] theorem AState.next_c (A : AState) (a : W) : (A.next a).c = A.c := rfl
@[simp] theorem AState.next_v (A : AState) (a : W) : (A.next a).v = A.v := rfl
@[simp] theorem AState.next_cells (A : AState) (a : W) : (A.next a).cells = A.cells := rfl
@[simp] theorem AState.next_ws (A : AState) (a : W) : (A.next a).ws = A.ws := rfl
@[simp] theorem AState.next_draws (A : AState) (a : W) : (A.next a).draws = A.draws := rfl

/-- Pointwise `Holds` of two lists. -/
inductive HoldsL (ρ : Nat → W) : List AV → List W → Prop
  | nil : HoldsL ρ [] []
  | cons {a : AV} {c : W} {as : List AV} {cs : List W} :
      a.Holds ρ c → HoldsL ρ as cs → HoldsL ρ (a :: as) (c :: cs)

theorem withRam_self (g : GState) : g.withRam g.cpu.ram = g := rfl
theorem withRam_withRam (g : GState) (m m' : Mem) : (g.withRam m).withRam m' = g.withRam m' := rfl

theorem foldl_bind_none {α : Type} (L : List α) (f : AState → α → Option AState) :
    L.foldl (fun B? x => B?.bind fun B => f B x) none = none := by
  induction L <;> simp_all

theorem ofNat_four_succ (k : Nat) :
    BitVec.ofNat 32 (4 * k) + 4 = BitVec.ofNat 32 (4 * (k + 1)) := by
  rw [show 4 * (k + 1) = 4 * k + 4 by omega, BitVec.ofNat_add]; rfl

/-- `push`: the abstract stores match `storeWords`. -/
theorem push_words (hs : Sat cx ρ) {A : AState} {g : GState} (hc0 : Conc cx ρ rest A g ram0)
    {pcw : W} (hpc : A.pc = .val pcw) {base : AV} {bc : W} (hb : base.Holds ρ bc) :
    ∀ (L : List (Fin 16)) (k0 : Nat) (B B' : AState) (m : Mem),
      Conc cx ρ rest B (g.withRam m) ram0 →
      (L.zip (List.range' k0 L.length)).foldl (fun B? p => B?.bind fun B =>
          astore cx B (avAdd base (.val (BitVec.ofNat 32 (4 * p.2)))) 4 (A.get p.1)) (some B) = some B' →
      ∃ m', storeWords m (bc + BitVec.ofNat 32 (4 * k0)) (L.map g.cpu.rv) = some m' ∧
        Conc cx ρ rest B' (g.withRam m') ram0 ∧
        (L ≠ [] → (bc + BitVec.ofNat 32 (4 * k0)).toNat % 4 = 0) := by
  intro L
  induction L with
  | nil =>
    intro k0 B B' m hc h
    simp only [List.zip_nil_left, List.foldl_nil, Option.some.injEq] at h; subst h
    exact ⟨m, rfl, hc, fun h => absurd rfl h⟩
  | cons r L ih =>
    intro k0 B B' m hc h
    simp only [List.length_cons, List.range'_succ, List.zip_cons_cons, List.foldl_cons,
      Option.bind_some] at h
    cases hB1 : astore cx B (avAdd base (.val (BitVec.ofNat 32 (4 * k0)))) 4 (A.get r) with
    | none => rw [hB1, foldl_bind_none] at h; simp at h
    | some B1 =>
      rw [hB1] at h
      obtain ⟨hram, hal, hc1⟩ := astore_sound hs hc (Or.inr (Or.inr rfl)) hB1
        (holds_avAdd hb (show (AV.val _).Holds ρ (BitVec.ofNat 32 (4 * k0)) from rfl))
        (get_holds hc0 hpc r)
      simp only [withRam_withRam, wrN] at hc1
      obtain ⟨m', hm', hc', -⟩ := ih (k0 + 1) B1 B' _ hc1 h
      refine ⟨m', ?_, hc', fun _ => hal⟩
      simp only [List.map_cons, storeWords, hram, ite_true]
      rw [BitVec.add_assoc, ofNat_four_succ]
      simpa [Gba.GState.withRam] using hm'

/-- `pop`: the abstract loads match `loadWords`. -/
theorem pop_words (hs : Sat cx ρ) (hrom : RomOK cx rom) {A : AState} {g : GState}
    (hc : Conc cx ρ rest A g ram0) {sp : AV} {spc : W} (hsp : sp.Holds ρ spc) :
    ∀ (n k0 : Nat) (vs : List AV),
      (List.range' k0 n).mapM (fun k => aload cx A (avAdd sp (.val (BitVec.ofNat 32 (4 * k)))) 4) = some vs →
      ∃ cvs, loadWords g.cpu rom (spc + BitVec.ofNat 32 (4 * k0)) n = some cvs ∧
        HoldsL ρ vs cvs ∧
        (0 < n → (spc + BitVec.ofNat 32 (4 * k0)).toNat % 4 = 0) := by
  intro n
  induction n with
  | zero =>
    intro k0 vs h
    simp only [List.range'_zero, List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h
    exact ⟨[], rfl, .nil, fun h => absurd h (by omega)⟩
  | succ n ih =>
    intro k0 vs h
    rw [List.range'_succ, List.mapM_cons] at h
    cases hv : aload cx A (avAdd sp (.val (BitVec.ofNat 32 (4 * k0)))) 4 with
    | none => simp [hv] at h
    | some v =>
      cases hr : (List.range' (k0 + 1) n).mapM
          (fun k => aload cx A (avAdd sp (.val (BitVec.ofNat 32 (4 * k)))) 4) with
      | none => simp [hv, hr] at h
      | some vs' =>
        simp [hv, hr] at h; subst h
        obtain ⟨hal, m, hm, hvh⟩ := aload_sound hs hrom hc (Or.inr (Or.inr rfl)) hv
          (holds_avAdd hsp (show (AV.val _).Holds ρ (BitVec.ofNat 32 (4 * k0)) from rfl))
        obtain ⟨cvs, hcvs, hF, -⟩ := ih (k0 + 1) vs' hr
        refine ⟨_ :: cvs, ?_, .cons hvh hF, fun _ => hal⟩
        simp only [loadWords, hm, Option.bind_eq_bind, Option.bind_some]
        rw [BitVec.add_assoc, ofNat_four_succ, hcvs]; rfl

theorem setRegs_holds {vs : List AV} {cvs : List W} (hF : HoldsL ρ vs cvs) :
    ∀ (regs : List (Fin 16)) (B : AState) (s : State), (∀ j, j ≠ 15 → (B.regs j).Holds ρ (s.r j)) →
      ∀ j, j ≠ 15 → (((regs.zip vs).foldl (fun B p => B.set p.1 p.2) B).regs j).Holds ρ
        ((setRegs s regs cvs).r j) := by
  induction hF with
  | nil => intro regs B s h; cases regs <;> simpa [setRegs] using h
  | cons hab _ ih =>
    intro regs B s h
    cases regs with
    | nil => simpa [setRegs] using h
    | cons r rs =>
      simp only [List.zip_cons_cons, List.foldl_cons, setRegs]
      apply ih
      intro j hj
      simp only [AState.set_regs, State.set_r]
      split
      · exact hab
      · exact h j hj

theorem foldl_setp_other (L : List (Fin 16 × AV)) (B : AState) :
    let C := L.foldl (fun B p => B.set p.1 p.2) B
    C.pc = B.pc ∧ C.n = B.n ∧ C.z = B.z ∧ C.c = B.c ∧ C.v = B.v ∧ C.cells = B.cells ∧
      C.ws = B.ws ∧ C.draws = B.draws := by
  induction L generalizing B with
  | nil => simp
  | cons p ps ih => simpa [List.foldl_cons, AState.set] using ih (B.set p.1 p.2)

theorem setRegs_ram (s : State) : ∀ (regs : List (Fin 16)) (vs : List W),
    (setRegs s regs vs).ram = s.ram ∧ (setRegs s regs vs).n = s.n ∧ (setRegs s regs vs).z = s.z ∧
      (setRegs s regs vs).c = s.c ∧ (setRegs s regs vs).v = s.v := by
  intro regs
  induction regs generalizing s with
  | nil => intro vs; simp [setRegs]
  | cons r rs ih =>
    intro vs
    cases vs with
    | nil => simp [setRegs]
    | cons v vs => simpa [setRegs] using ih (s.set r v) vs

theorem conc_set_next {A : AState} {g : GState} (hc : Conc cx ρ rest A g ram0) (j : Fin 16)
    {v : AV} {y : W} (hv : j ≠ 15 → v.Holds ρ y) (pcw : W) :
    Conc cx ρ rest ((A.set j v).next pcw) ⟨(g.cpu.set j y).set 15 (pcw + 2), g.draws, g.calls⟩ ram0 := by
  refine ⟨?_, by simp [AState.next, AV.Holds], hc.n, hc.z, hc.c, hc.v, hc.cells, hc.draws, hc.frame⟩
  intro k hk
  simp only [AState.next, AState.set_regs, State.set_r, hk, ite_false]
  split
  · subst_vars; exact hv hk
  · exact hc.regs k hk

theorem exec_push (cfg : Cfg) (rom : Mem) (s : State) (lr : Bool) (list : Nat) :
    exec cfg rom s (.push lr list) =
      if regsOf list ++ (if lr then [14] else []) = [] then .fault (.unsupported s.pc) else
      match storeWords s.ram ((s.r 13 - BitVec.ofNat 32 (4 * (regsOf list ++ (if lr then [14] else [])).length)) &&& ~~~3)
          ((regsOf list ++ (if lr then [14] else [])).map s.rv) with
      | some m => .ok ({ (s.set 13 (s.r 13 - BitVec.ofNat 32 (4 * (regsOf list ++ (if lr then [14] else [])).length)))
          with ram := m }.set 15 (s.pc + 2))
      | none => .fault (.abort s.pc (s.r 13 - BitVec.ofNat 32 (4 * (regsOf list ++ (if lr then [14] else [])).length))) := rfl

theorem exec_pop (cfg : Cfg) (rom : Mem) (s : State) (list : Nat) :
    exec cfg rom s (.pop false list) =
      if (regsOf list).length + 0 = 0 then .fault (.unsupported s.pc) else
      match loadWords s rom (s.r 13 &&& ~~~3) ((regsOf list).length + 0) with
      | none => .fault (.abort s.pc (s.r 13))
      | some vs => .ok (((setRegs s (regsOf list) vs).set 13
          (s.r 13 + BitVec.ofNat 32 (4 * ((regsOf list).length + 0)))).set 15 (s.pc + 2)) := rfl

theorem aMem_sound (cfg : Cfg) (rom : Mem) (hs : Sat cx ρ) (hrom : RomOK cx rom)
    {A : AState} {g : GState} (hc : Conc cx ρ rest A g ram0) {pcw : W} (hpc : A.pc = .val pcw)
    {i : Instr} {B : AState} (h : aMem cx A pcw i = some B) :
    ∃ s', exec cfg rom g.cpu i = .ok s' ∧ Conc cx ρ rest B ⟨s', g.draws, g.calls⟩ ram0 := by
  have hp15 := pc_eq hc hpc
  have hpcs : g.cpu.pc = pcw := hp15
  have hget := get_holds hc hpc
  cases i with
  | ldrLit rd off =>
    simp only [aMem, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    obtain ⟨y, hy, hyv⟩ := loadV_of_aload (k := .w) hs hrom hc (by simp) hv rfl
    refine ⟨_, by rw [exec_ldrLit, hpcs, hy], ?_⟩
    exact conc_set_next hc rd (fun _ => hyv) pcw
  | load k rd rb off =>
    simp only [aMem] at h
    split at h
    · simp at h
    · rename_i hk
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨v, hv, rfl⟩ := h
      obtain ⟨y, hy, hyv⟩ := loadV_of_aload hs hrom hc hk hv (holds_avAdd (hget rb) (offAV_holds hc hpc off))
      refine ⟨_, by rw [exec_load, hy, hpcs], ?_⟩
      exact conc_set_next hc rd (fun _ => hyv) pcw
  | store k rd rb off =>
    simp only [aMem, Option.map_eq_some_iff] at h
    obtain ⟨B1, hB1, rfl⟩ := h
    have hsz : sizeOK (stSz k) := by cases k <;> simp [stSz, sizeOK]
    obtain ⟨hram, hal, hc1⟩ := astore_sound hs hc hsz hB1
      (holds_avAdd (hget rb) (offAV_holds hc hpc off)) (hget rd)
    refine ⟨_, by rw [exec_store, storeV_eq hram hal, hpcs], ?_⟩
    exact conc_next hc1 pcw
  | push lr list =>
    simp only [aMem] at h
    by_cases hne : (regList list ++ if lr = true then [14] else []) = []
    · simp only [hne, ↓reduceIte] at h; simp at h
    · simp only [hne, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨B', hB', rfl⟩ := h
      have hb := holds_avSub (hget 13) (show (AV.val _).Holds ρ
        (BitVec.ofNat 32 (4 * (regList list ++ if lr = true then [14] else []).length)) from rfl)
      simp only [State.rv, show (13 : Fin 16) ≠ 15 by decide, ite_false] at hb
      rw [List.range_eq_range'] at hB'
      obtain ⟨m', hm', hc', hal⟩ := push_words hs hc hpc hb _ 0 A B' g.cpu.ram (withRam_self g ▸ hc) hB'
      simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at hm' hal
      have hal' := hal hne
      have hand : (g.cpu.r 13 - BitVec.ofNat 32 (4 * (regList list ++ if lr = true then [14] else []).length))
          &&& ~~~3 = g.cpu.r 13 - BitVec.ofNat 32 (4 * (regList list ++ if lr = true then [14] else []).length) :=
        and_not_of_mod (k := 3) (by omega) hal'
      refine ⟨({ (g.cpu.set 13 (g.cpu.r 13 - BitVec.ofNat 32
          (4 * (regList list ++ if lr = true then [14] else []).length))) with ram := m' }).set 15 (pcw + 2),
          ?_, ?_⟩
      · rw [exec_push]
        simp only [regList] at hne
        rw [if_neg hne]
        simp only [regList] at hm' hand
        rw [hand, hm', hpcs]; rfl
      · exact conc_set_next hc' 13 (v := avSub (A.get 13) _) (y := g.cpu.r 13 - _) (fun _ => hb) pcw
  | pop pc list =>
    cases pc with
    | true => simp [aMem] at h
    | false =>
      simp only [aMem, Bool.false_eq_true, ite_false] at h
      split at h
      · simp at h
      · rename_i hne
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨vs, hvs, rfl⟩ := h
        have hsp := hget 13
        simp only [State.rv, show (13 : Fin 16) ≠ 15 by decide, ite_false] at hsp
        rw [List.range_eq_range'] at hvs
        obtain ⟨cvs, hcvs, hF, hal⟩ := pop_words hs hrom hc hsp _ 0 vs hvs
        simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at hcvs hal
        have hlen : 0 < (regList list).length := List.length_pos_iff.mpr hne
        have hand : g.cpu.r 13 &&& ~~~3 = g.cpu.r 13 := and_not_of_mod (k := 3) (by omega) (hal hlen)
        simp only [regList] at hne hlen hcvs hand
        have hn0 : ¬ ((regsOf list).length + 0 = 0) := by omega
        refine ⟨_, by rw [exec_pop, if_neg hn0, hand, Nat.add_zero, hcvs, hpcs] <;> rfl, ?_⟩
        obtain ⟨-, hfn, hfz, hfc, hfv, hcells, hws, hdraws⟩ :=
          foldl_setp_other ((regList list).zip vs) A
        obtain ⟨hrr, hrn, hrz, hrc, hrv⟩ := setRegs_ram g.cpu (regsOf list) cvs
        refine ⟨?_, by simp [AState.next, AV.Holds], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro j hj
          simp only [AState.next_regs, AState.set_regs, State.set_r, hj, ite_false]
          split
          · exact holds_avAdd hsp (by simp [AV.Holds, regList])
          · exact setRegs_holds hF (regsOf list) A g.cpu (fun k hk => hc.regs k hk) j hj
        · intro b hb; simp only [AState.next_n, AState.set_n, hfn] at hb
          simp only [State.set_n, hrn]; exact hc.n b hb
        · intro b hb; simp only [AState.next_z, AState.set_z, hfz] at hb
          simp only [State.set_z, hrz]; exact hc.z b hb
        · intro b hb; simp only [AState.next_c, AState.set_c, hfc] at hb
          simp only [State.set_c, hrc]; exact hc.c b hb
        · intro b hb; simp only [AState.next_v, AState.set_v, hfv] at hb
          simp only [State.set_v, hrv]; exact hc.v b hb
        · intro c hcm
          simp only [AState.next_cells, AState.set_cells, hcells] at hcm
          simp only [State.set_ram, hrr]; exact hc.cells c hcm
        · simp only [AState.next_draws, AState.set_draws, hdraws]; exact hc.draws
        · intro a ha
          simp only [AState.next_ws, AState.set_ws, hws] at ha
          simp only [State.set_ram, hrr]; exact hc.frame a ha
  | _ => simp [aMem] at h

end

end SafariRom.Sym
