import SafariRom.Proof.Cells

/-!
# Abstract loads and stores against `loadV` / `storeV`
-/

set_option linter.unusedSimpArgs false

namespace SafariRom.Sym

open Thumb Gba

/-! ## Concrete aligned accesses -/

theorem and_not_of_mod {x : W} {k : Nat} (hk : k = 1 ∨ k = 3) (h : x.toNat % (k + 1) = 0) :
    x &&& ~~~(BitVec.ofNat 32 k) = x := by
  have h' : x &&& BitVec.ofNat 32 k = 0 := by
    apply BitVec.eq_of_toNat_eq
    rcases hk with rfl | rfl
    · simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
      rw [show (1 : Nat) % 2 ^ 32 = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; simpa using h
    · simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
      rw [show (3 : Nat) % 2 ^ 32 = 2 ^ 2 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; simpa using h
  rcases hk with rfl | rfl <;> bv_decide

theorem rotateRight_zero (x : W) : x.rotateRight 0 = x := by bv_decide

theorem loadV_w {s : State} {rom : Mem} {x : W} (h : x.toNat % 4 = 0) :
    loadV s rom .w x = (s.src rom x).map fun m => readN m x 4 := by
  have : x &&& ~~~3 = x := and_not_of_mod (k := 3) (by omega) h
  simp only [loadV, this, h, Nat.mul_zero, rotateRight_zero, readN]

theorem loadV_h {s : State} {rom : Mem} {x : W} (h : x.toNat % 2 = 0) :
    loadV s rom .h x = (s.src rom x).map fun m => readN m x 2 := by
  have : x &&& ~~~1 = x := and_not_of_mod (k := 1) (by omega) h
  simp only [loadV, this, h, Nat.mul_zero, rotateRight_zero, readN]

theorem loadV_b {s : State} {rom : Mem} {x : W} :
    loadV s rom .b x = (s.src rom x).map fun m => readN m x 1 := rfl

theorem loadV_sb {s : State} {rom : Mem} {x : W} :
    loadV s rom .sb x = (s.src rom x).map fun m => ((readN m x 1).setWidth 8).signExtend 32 := by
  simp only [loadV, readN]
  congr 1; funext m; congr 1; bv_decide

theorem storeV_eq {s : State} {k : St} {x v : W} (hram : inRam x = true)
    (hal : x.toNat % stSz k = 0) : storeV s k x v = some (wrN s.ram x v (stSz k)) := by
  cases k <;> simp_all [storeV, stSz, wrN]

theorem readN_lt (m : Mem) (x : W) (n : Nat) (hn : sizeOK n) : (readN m x n).toNat < 2 ^ (8 * n) := by
  rcases hn with rfl | rfl | rfl
  · simp only [readN, BitVec.toNat_setWidth]; have := (m x).isLt; omega
  · simp only [readN, BitVec.toNat_setWidth]; have := (rd16 m x).isLt; omega
  · exact (readN m x 4).isLt

/-! ## Regions -/

theorem inRam_of (x : W) (h : (0x02000000 ≤ x.toNat ∧ x.toNat < 0x02040000) ∨
    (0x03000000 ≤ x.toNat ∧ x.toNat < 0x03008000)) : inRam x = true := by
  simp only [inRam, inEwram, inIwram, Bool.or_eq_true, decide_eq_true_eq]; omega

theorem not_inRam_of_rom (x : W) (h : 0x08000000 ≤ x.toNat) : inRam x = false := by
  simp only [inRam, inEwram, inIwram, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega

theorem inRom_of (x : W) (h : 0x08000000 ≤ x.toNat ∧ x.toNat < 0x09000000) : inRom x = true := by
  simp only [inRom, decide_eq_true_eq]; omega

/-! ## The footprint view of the ROM -/

/-- The ROM agrees with the executor's footprint. -/
def RomOK (cx : ExCtx) (rom : Mem) : Prop :=
  ∀ a b, fpByte cx a = some b → rom (BitVec.ofNat 32 a) = b.toBitVec

theorem fpMem_rom {cx : ExCtx} {rom : Mem} (hrom : RomOK cx rom) {x n : Nat} (hn : sizeOK n)
    (hx : x + n ≤ 2 ^ 32) (h : fpHas cx x n = true) :
    readN rom (BitVec.ofNat 32 x) n = readN (fpMem cx) (BitVec.ofNat 32 x) n := by
  apply readN_congr _ _ hn
  intro j hj
  simp only [fpHas, List.all_eq_true, List.mem_range, Option.isSome_iff_exists] at h
  obtain ⟨b, hb⟩ := h j hj
  have e : BitVec.ofNat 32 x + BitVec.ofNat 32 j = BitVec.ofNat 32 (x + j) := by
    rw [BitVec.ofNat_add]
  have ht : (BitVec.ofNat 32 (x + j)).toNat = x + j := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [e, hrom _ _ hb]
  simp only [fpMem, ht, hb]

section
variable {cx : ExCtx} {ρ : Nat → W} {rest : List Nat} {A : AState} {g : GState} {ram0 : Mem}

theorem ram_rom_disjoint {a b : Addr} {n m : Nat} (hs : Sat cx ρ) (hb : ramOK cx b m = true)
    (ha : romOK cx a n = true) : a ≠ b := by
  intro e; subst e
  cases a with
  | abs x =>
    simp only [romOK, Bool.and_eq_true, inR_iff, romR] at ha
    simp only [ramOK, Bool.and_eq_true, Bool.or_eq_true, inR_iff, ewram, iwram, Addr.span] at hb
    omega
  | base i o => simp [romOK] at ha

theorem aread_ram (hs : Sat cx ρ) (hc : Conc cx ρ rest A g ram0) {a : Addr} {n : Nat}
    (hn : sizeOK n) (hok : ramOK cx a n = true) :
    (aread cx A a n).Holds ρ (readN g.cpu.ram (a.at ρ) n) := by
  unfold aread
  split
  · rename_i c hfind
    have hmem := List.mem_of_find?_eq_some hfind
    have hp := List.find?_some hfind
    simp only [decide_eq_true_eq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact (hc.cells c hmem).2.2
  · have hlt := readN_lt g.cpu.ram (a.at ρ) n hn
    have hrng : (AV.rng 0 (2 ^ (8 * n))).Holds ρ (readN g.cpu.ram (a.at ρ) n) := by
      simp only [AV.Holds]; omega
    split
    · split
      · rename_i x hrom
        exact absurd rfl (ram_rom_disjoint hs hok hrom)
      · exact hrng
    · exact hrng

theorem aread_rom (hs : Sat cx ρ) (hrom : RomOK cx rom) (hc : Conc cx ρ rest A g ram0)
    {a : Addr} {n : Nat} (hn : sizeOK n) (hok : romOK cx a n = true) :
    (aread cx A a n).Holds ρ (readN rom (a.at ρ) n) := by
  unfold aread
  split
  · rename_i c hfind
    have hmem := List.mem_of_find?_eq_some hfind
    have hp := List.find?_some hfind
    simp only [decide_eq_true_eq] at hp
    exact absurd hp.1.symm (ram_rom_disjoint hs (hc.cells c hmem).1 hok)
  · have hlt := readN_lt rom (a.at ρ) n hn
    cases a with
    | base i o => simp [romOK] at hok
    | abs x =>
      simp only [hok, if_true]
      simp only [romOK, Bool.and_eq_true, inR_iff, romR] at hok
      split
      · rename_i hhas
        simp only [AV.Holds, Addr.at]
        exact fpMem_rom hrom hn (by omega) hhas
      · simp only [AV.Holds]; omega

/-- The concrete state with a new RAM. -/
def _root_.SafariRom.Gba.GState.withRam (g : GState) (m : Mem) : GState := { g with cpu := { g.cpu with ram := m } }

theorem awrite_conc (hs : Sat cx ρ) (hc : Conc cx ρ rest A g ram0) {a : Addr} {n : Nat}
    (hn : sizeOK n) (hok : ramOK cx a n = true) {v : AV} {y : W} (hv : v.Holds ρ y) :
    Conc cx ρ rest (awrite cx A a n v) (g.withRam (wrN g.cpu.ram (a.at ρ) y n)) ram0 := by
  obtain ⟨hx, hal, hr⟩ := ramOK_conc hs hn hok
  have hn4 : n ≤ 4 := by rcases hn with rfl | rfl | rfl <;> omega
  have hxa : (a.at ρ).toNat + n ≤ 2 ^ 32 := by omega
  refine ⟨hc.regs, hc.pc, hc.n, hc.z, hc.c, hc.v, ?_, hc.draws, ?_⟩
  · intro c hcm
    simp only [awrite, List.mem_append, List.mem_filter, List.mem_singleton] at hcm
    rcases hcm with ⟨hcm, hd⟩ | rfl
    · obtain ⟨hok', hsz', hval⟩ := hc.cells c hcm
      refine ⟨hok', hsz', ?_⟩
      obtain ⟨hx', -, hr'⟩ := ramOK_conc hs hsz' hok'
      have hd' := disjoint_conc hs hd
      simp only [SafariRom.Gba.GState.withRam]
      rw [readN_wr_disj _ _ _ _ _ _ hn hsz' hxa (by omega) (by omega)]
      exact hval
    · refine ⟨hok, hn, ?_⟩
      simp only [SafariRom.Gba.GState.withRam]
      rw [readN_wr_same _ _ _ _ hn]
      unfold avTrunc
      split
      · rename_i h4; simp [h4] at *; exact hv
      · rename_i h4
        cases v with
        | val w => simp only [AV.Holds] at hv ⊢; rw [hv]
        | _ =>
          simp only [AV.Holds]
          have : (y &&& BitVec.ofNat 32 (2 ^ (8 * n) - 1)).toNat < 2 ^ (8 * n) := by
            rw [BitVec.toNat_and, BitVec.toNat_ofNat]
            have hy := y.isLt
            rcases hn with rfl | rfl | rfl
            · have := Nat.and_le_right (n := y.toNat) (m := (2 ^ (8 * 1) - 1) % 2 ^ 32); omega
            · have := Nat.and_le_right (n := y.toNat) (m := (2 ^ (8 * 2) - 1) % 2 ^ 32); omega
            · omega
          omega
  · intro b hb
    simp only [awrite, List.mem_append, List.mem_singleton] at hb
    simp only [SafariRom.Gba.GState.withRam]
    have hnot := hb (Win.ofAddr a n) (Or.inr rfl)
    have hout : b.toNat < (a.at ρ).toNat ∨ (a.at ρ).toNat + n ≤ b.toNat := by
      cases a with
      | abs x => simp only [Win.ofAddr, Win.Mem, Addr.num] at hnot hx; omega
      | base i o => simp only [Win.ofAddr, Win.Mem, Addr.num] at hnot hx; omega
    rw [wrN_other _ _ _ _ _ hn hxa hout]
    exact hc.frame b fun w hw => hb w (Or.inl hw)

theorem aforget_conc (hs : Sat cx ρ) (hc : Conc cx ρ rest A g ram0) (w : Win) {m : Mem}
    (hm : ∀ x, ¬ w.Mem ρ x → m x = g.cpu.ram x) :
    Conc cx ρ rest (aforget cx A w) (g.withRam m) ram0 := by
  refine ⟨hc.regs, hc.pc, hc.n, hc.z, hc.c, hc.v, ?_, hc.draws, ?_⟩
  · intro c hcm
    simp only [aforget, List.mem_filter] at hcm
    obtain ⟨hcm, hd⟩ := hcm
    obtain ⟨hok', hsz', hval⟩ := hc.cells c hcm
    refine ⟨hok', hsz', ?_⟩
    simp only [SafariRom.Gba.GState.withRam]
    rw [cell_unchanged hs hok' hsz' (m := g.cpu.ram) (m' := m)]
    · exact hval
    · intro x h1 h2
      apply hm
      intro hw
      have := disjWin_conc hs hd hw
      omega
  · intro b hb
    simp only [aforget, List.mem_append, List.mem_singleton] at hb
    simp only [SafariRom.Gba.GState.withRam]
    rw [hm b (fun hw => hb w (Or.inr rfl) hw)]
    exact hc.frame b fun w' hw' => hb w' (Or.inl hw')

theorem addrOf_at {av : AV} {a : Addr} {x : W} (h : addrOf av = some a) (hx : av.Holds ρ x) :
    a.at ρ = x := by
  cases av with
  | val w =>
    simp only [addrOf, Option.some.injEq] at h; subst h
    simp only [AV.Holds] at hx; subst hx; simp [Addr.at]
  | lin i k off =>
    simp only [addrOf] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      simp only [AV.Holds] at hx; subst hx
      subst_vars; simp [Addr.at, BitVec.ofInt_toInt]
    · simp at h
  | rng _ _ => simp [addrOf] at h
  | top => simp [addrOf] at h

theorem aload_sound (hs : Sat cx ρ) (hrom : RomOK cx rom) (hc : Conc cx ρ rest A g ram0)
    {av v : AV} {n : Nat} (hn : sizeOK n) (h : aload cx A av n = some v) {x : W}
    (hx : av.Holds ρ x) :
    x.toNat % n = 0 ∧ ∃ m, g.cpu.src rom x = some m ∧ v.Holds ρ (readN m x n) := by
  have hn1 : 1 ≤ n := by rcases hn with rfl | rfl | rfl <;> omega
  unfold aload at h
  split at h
  · rename_i a ha
    have hax := addrOf_at ha hx
    split at h
    · rename_i hok
      simp only [Option.some.injEq] at h; subst h
      rcases Bool.or_eq_true _ _ |>.mp hok with hram | hrom'
      · obtain ⟨hnum, hal, hr⟩ := ramOK_conc hs hn hram
        refine ⟨by rw [← hax]; rcases hn with rfl | rfl | rfl <;> omega, g.cpu.ram, ?_, ?_⟩
        · have : inRam x = true := by rw [← hax]; apply inRam_of; omega
          simp [State.src, this]
        · rw [← hax]; exact aread_ram hs hc hn hram
      · have hb : a.aligned cx n = true ∧ ∃ y, a = .abs y ∧ 0x08000000 ≤ y ∧ y + n ≤ 0x09000000 := by
          cases a with
          | abs y =>
            simp only [romOK, Bool.and_eq_true, inR_iff, romR] at hrom'
            exact ⟨hrom'.1, y, rfl, by omega, by omega⟩
          | base _ _ => simp [romOK] at hrom'
        obtain ⟨hal, y, rfl, hy1, hy2⟩ := hb
        have hxy : x.toNat = y := by
          rw [← hax]; simp only [Addr.at, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have hal' := aligned_num hs hn hal
        simp only [Addr.num] at hal'
        refine ⟨by rcases hn with rfl | rfl | rfl <;> omega, rom, ?_, ?_⟩
        · have h1 : inRam x = false := not_inRam_of_rom x (by omega)
          have h2 : inRom x = true := inRom_of x (by omega)
          simp [State.src, h1, h2]
        · rw [← hax]; exact aread_rom hs hrom hc hn hrom'
    · simp at h
  · split at h
    · rename_i lo len hnone
      split at h
      · rename_i hcond
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨rfl, hlen, hreg⟩ := hcond
        simp only [AV.Holds] at hx
        refine ⟨by omega, ?_⟩
        simp only [Bool.or_eq_true, inR_iff, ewram, iwram, romR] at hreg
        have hlt (m : Mem) : (AV.rng 0 256).Holds ρ (readN m x 1) := by
          have := readN_lt m x 1 (Or.inl rfl); simp only [AV.Holds]; omega
        rcases hreg with (h1 | h1) | h1
        · exact ⟨g.cpu.ram, by simp [State.src, inRam_of x (by omega)], hlt _⟩
        · exact ⟨g.cpu.ram, by simp [State.src, inRam_of x (by omega)], hlt _⟩
        · exact ⟨rom, by simp [State.src, not_inRam_of_rom x (by omega), inRom_of x (by omega)],
            hlt _⟩
      · simp at h
    · simp at h

theorem astore_sound (hs : Sat cx ρ) (hc : Conc cx ρ rest A g ram0) {av v : AV} {n : Nat}
    (hn : sizeOK n) {B : AState} (h : astore cx A av n v = some B) {x y : W}
    (hx : av.Holds ρ x) (hy : v.Holds ρ y) :
    inRam x = true ∧ x.toNat % n = 0 ∧ Conc cx ρ rest B (g.withRam (wrN g.cpu.ram x y n)) ram0 := by
  have hn1 : 1 ≤ n := by rcases hn with rfl | rfl | rfl <;> omega
  unfold astore at h
  split at h
  · rename_i a ha
    have hax := addrOf_at ha hx
    split at h
    · rename_i hok
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨hnum, hal, hr⟩ := ramOK_conc hs hn hok
      refine ⟨by rw [← hax]; apply inRam_of; omega, by rw [← hax]; rcases hn with rfl | rfl | rfl <;> omega, ?_⟩
      rw [← hax]; exact awrite_conc hs hc hn hok hy
    · simp at h
  · simp at h

end

end SafariRom.Sym
