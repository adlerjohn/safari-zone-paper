import SafariRom.Proof.Contracts
import SafariRom.SymCheck

/-!
# From a checked symbolic run to a run of a routine

`routine_run`: if the executor, started from `callState …` in context
`mkCtx …`, stops after fewer than `fuel` steps, then `runCall` on any call
satisfying `CallOK` (with Safari fields and draws matching the abstract
start state) stops, in a state described by the executor's final state.
The decode lemmas read the routine's results back from that description.
-/

set_option linter.unusedSimpArgs false

namespace SafariRom.Sym

open Thumb Gba Safari

/-! ## The ROM matches the footprint -/

/-- `Safari.RomMatches`, restated in the Mathlib-free part. -/
def FpMatches (rom : Mem) : Prop :=
  ∀ p ∈ footprint, ∀ (i : Nat) (h : i < p.2.length),
    rom (BitVec.ofNat 32 (p.1 + i)) = (p.2[i]).toBitVec

theorem romOK_of_fp {rom : Mem} (h : FpMatches rom) {cx : ExCtx} (hcx : cx.rom = footprintArr) :
    RomOK cx rom := by
  intro a b hb
  unfold fpByte at hb
  rw [hcx] at hb
  obtain ⟨p, hp, hpb⟩ := List.exists_of_findSome?_eq_some hb
  split at hpb
  · rename_i hle
    simp only [footprintArr, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    simp only [List.getElem?_toArray] at hpb
    obtain ⟨hi, hqi⟩ := List.getElem?_eq_some_iff.mp hpb
    have := h q hq (a - q.1) hi
    rw [show q.1 + (a - q.1) = a by omega, hqi] at this
    exact this
  · simp at hpb

/-! ## The start of a run -/

/-- The GBA state `runCall` starts from. -/
def startG (c : Call) (s : SafariState) (ds : List Nat) : GState :=
  ⟨{ c.st with ram := withSafari c.st.ram s }, ds, 0⟩

theorem runCall_eq (cfg : Cfg) (rom : Mem) (c : Call) (s : SafariState) (ds : List Nat)
    (stop : W → Bool) : runCall cfg rom c s ds stop = grun cfg rom c.junk stop fuel (startG c s ds) :=
  rfl

/-- The values of the symbols at a call. -/
def rhoOf (st : State) (s : SafariState) (M : Nat) (ds : List Nat) : Nat → W := fun i =>
  if i = sP then BitVec.ofNat 32 (structPtr st.ram)
  else if i = sS then st.r 13
  else if i = sR then retAddr st
  else if i = sF then BitVec.ofNat 32 (w32 st.ram sym_gBattleTypeFlags)
  else if i = sB then BitVec.ofNat 32 s.balls
  else if i = sFa then BitVec.ofNat 32 s.factor
  else if i = sE then BitVec.ofNat 32 s.escape
  else if i = sBt then BitVec.ofNat 32 s.bait
  else if i = sRk then BitVec.ofNat 32 s.rock
  else if i = sM then BitVec.ofNat 32 M
  else BitVec.ofNat 32 (ds.getD (i - sD) 0)

/-- Every Safari field fits in a byte. -/
def Small (s : SafariState) : Prop :=
  s.balls < 256 ∧ s.factor < 256 ∧ s.escape < 256 ∧ s.bait < 256 ∧ s.rock < 256

/-- The draws are in the classes of the abstract start state. -/
def DrawsSat (dsyms : List SymInfo) (ds : List Nat) : Prop :=
  ∀ j, (dsyms.getD j SymInfo.any).Sat (BitVec.ofNat 32 (ds.getD j 0))

theorem retAddr_facts {st : State} (h : (st.r 14).getLsbD 0 = true) :
    retAddr st + 1 = st.r 14 ∧ (retAddr st).toNat % 2 = 0 ∧ (retAddr st).toNat ≤ 2 ^ 32 - 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := lr_facts h
  have e : retAddr st = st.r 14 - 1#32 := h2.symm
  rw [e]; exact ⟨h1, h3, h4⟩

theorem toNat_ofNat_lt {x : Nat} (h : x < 2 ^ 32) : (BitVec.ofNat 32 x).toNat = x := by
  simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem w32_lt (m : Mem) (a : Nat) : w32 m a < 2 ^ 32 := (rd32 m _).isLt

theorem mkCtx_sym_lo {dsyms : List SymInfo} {stops : List Nat} {con : Bool} {i : Nat} (h : i < 10) :
    (mkCtx dsyms stops con).sym i = baseSyms.getD i SymInfo.any := by
  simp only [ExCtx.sym, mkCtx, List.getD_eq_getElem?_getD, List.getElem?_append_left
    (show i < baseSyms.length by simp [baseSyms]; omega)]

theorem mkCtx_sym_hi {dsyms : List SymInfo} {stops : List Nat} {con : Bool} {i : Nat} (h : 10 ≤ i) :
    (mkCtx dsyms stops con).sym i = dsyms.getD (i - 10) SymInfo.any := by
  simp only [ExCtx.sym, mkCtx, List.getD_eq_getElem?_getD, List.getElem?_append_right
    (show baseSyms.length ≤ i by simp [baseSyms]; omega)]
  simp [baseSyms]

theorem byte_sat {x : Nat} (h : x < 256) : byteSym.Sat (BitVec.ofNat 32 x) := by
  refine ⟨Nat.zero_le _, ?_, Nat.mod_one _, fun m k h => by simp [byteSym] at h, by simp [byteSym]⟩
  simp only [byteSym]; rw [toNat_ofNat_lt (by omega)]; omega

theorem rhoOf_sat {e : Nat} {st : State} {s : SafariState} {M : Nat} {ds : List Nat}
    {dsyms : List SymInfo} {stops : List Nat} {con : Bool}
    (hcall : CallOK e st) (hsm : Small s) (hM : 1 ≤ M ∧ M ≤ 65535) (hds : DrawsSat dsyms ds) :
    Sat (mkCtx dsyms stops con) (rhoOf st s M ds) := by
  obtain ⟨-, ⟨hlr, -⟩, hspa, hsp1, hsp2, hpa, hp1, hp2, hfl⟩ := hcall
  obtain ⟨-, hev, hle⟩ := retAddr_facts hlr
  obtain ⟨hb, hf, he, hbt, hrk⟩ := hsm
  intro i
  by_cases hi : 10 ≤ i
  · rw [mkCtx_sym_hi hi]
    have hρ : rhoOf st s M ds i = BitVec.ofNat 32 (ds.getD (i - 10) 0) := by
      simp only [rhoOf, sP, sS, sR, sF, sB, sFa, sE, sBt, sRk, sM, sD]
      simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega, show i ≠ 3 by omega,
        show i ≠ 4 by omega, show i ≠ 5 by omega, show i ≠ 6 by omega, show i ≠ 7 by omega,
        show i ≠ 8 by omega, show i ≠ 9 by omega, ↓reduceIte]
    rw [hρ]; exact hds (i - 10)
  rw [mkCtx_sym_lo (by omega)]
  have hP : structPtr st.ram < 2 ^ 32 := by simp [sym_gHeap] at hp2; omega
  match i, hi with
  | 0, _ =>
    simp only [baseSyms, List.getD_cons_zero, rhoOf, sP, ↓reduceIte, SymInfo.Sat]
    rw [toNat_ofNat_lt hP]
    refine ⟨hp1, by omega, hpa, fun m k h => by simp at h, by simp⟩
  | 1, _ =>
    simp only [baseSyms, List.getD_cons_succ, List.getD_cons_zero, rhoOf, sP, sS, ↓reduceIte,
      SymInfo.Sat, Nat.one_ne_zero]
    exact ⟨hsp1, hsp2, hspa, fun m k h => by simp at h, by simp⟩
  | 2, _ =>
    simp only [baseSyms, List.getD_cons_succ, List.getD_cons_zero, rhoOf, sP, sS, sR, ↓reduceIte,
      SymInfo.Sat, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide]
    exact ⟨Nat.zero_le _, hle, hev, fun m k h => by simp at h, by simp⟩
  | 3, _ =>
    simp only [baseSyms, List.getD_cons_succ, List.getD_cons_zero, rhoOf, sP, sS, sR, sF, ↓reduceIte,
      SymInfo.Sat, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
      show (3 : Nat) ≠ 2 by decide]
    refine ⟨Nat.zero_le _, ?_, Nat.mod_one _, fun m k h => by simp at h, ?_⟩
    · have := w32_lt st.ram sym_gBattleTypeFlags; rw [toNat_ofNat_lt this]; omega
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, toNat_ofNat_lt (w32_lt _ _)]
      simpa using hfl
  | 4, _ => simp only [baseSyms, List.getD_cons_succ, List.getD_cons_zero, rhoOf, sP, sS, sR, sF, sB,
      ↓reduceIte]; simp only [show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide,
      show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide, ↓reduceIte]; exact byte_sat hb
  | 5, _ => simp only [baseSyms, List.getD_cons_succ, List.getD_cons_zero, rhoOf, sP, sS, sR, sF, sB,
      sFa, ↓reduceIte]; simp only [show (5 : Nat) ≠ 0 by decide, show (5 : Nat) ≠ 1 by decide,
      show (5 : Nat) ≠ 2 by decide, show (5 : Nat) ≠ 3 by decide, show (5 : Nat) ≠ 4 by decide,
      ↓reduceIte]; exact byte_sat hf
  | 6, _ => simp only [baseSyms, List.getD_cons_succ, List.getD_cons_zero, rhoOf, sP, sS, sR, sF, sB,
      sFa, sE, ↓reduceIte]; simp only [show (6 : Nat) ≠ 0 by decide, show (6 : Nat) ≠ 1 by decide,
      show (6 : Nat) ≠ 2 by decide, show (6 : Nat) ≠ 3 by decide, show (6 : Nat) ≠ 4 by decide,
      show (6 : Nat) ≠ 5 by decide, ↓reduceIte]; exact byte_sat he
  | 7, _ => simp only [baseSyms, List.getD_cons_succ, List.getD_cons_zero, rhoOf, sP, sS, sR, sF, sB,
      sFa, sE, sBt, ↓reduceIte]; simp only [show (7 : Nat) ≠ 0 by decide, show (7 : Nat) ≠ 1 by decide,
      show (7 : Nat) ≠ 2 by decide, show (7 : Nat) ≠ 3 by decide, show (7 : Nat) ≠ 4 by decide,
      show (7 : Nat) ≠ 5 by decide, show (7 : Nat) ≠ 6 by decide, ↓reduceIte]; exact byte_sat hbt
  | 8, _ => simp only [baseSyms, List.getD_cons_succ, List.getD_cons_zero, rhoOf, sP, sS, sR, sF, sB,
      sFa, sE, sBt, sRk, ↓reduceIte]; simp only [show (8 : Nat) ≠ 0 by decide,
      show (8 : Nat) ≠ 1 by decide, show (8 : Nat) ≠ 2 by decide, show (8 : Nat) ≠ 3 by decide,
      show (8 : Nat) ≠ 4 by decide, show (8 : Nat) ≠ 5 by decide, show (8 : Nat) ≠ 6 by decide,
      show (8 : Nat) ≠ 7 by decide, ↓reduceIte]; exact byte_sat hrk
  | 9, _ =>
    simp only [baseSyms, List.getD_cons_succ, List.getD_cons_zero, rhoOf, sP, sS, sR, sF, sB,
      sFa, sE, sBt, sRk, sM, ↓reduceIte]
    simp only [show (9 : Nat) ≠ 0 by decide, show (9 : Nat) ≠ 1 by decide, show (9 : Nat) ≠ 2 by decide,
      show (9 : Nat) ≠ 3 by decide, show (9 : Nat) ≠ 4 by decide, show (9 : Nat) ≠ 5 by decide,
      show (9 : Nat) ≠ 6 by decide, show (9 : Nat) ≠ 7 by decide, show (9 : Nat) ≠ 8 by decide,
      ↓reduceIte, SymInfo.Sat]
    rw [toNat_ofNat_lt (by omega)]
    exact ⟨hM.1, hM.2, Nat.mod_one _, fun m k h => by simp at h, by simp⟩
  | j + 10, h => exact (h (by omega)).elim

/-! ## RAM after `withSafari` -/

theorem ofNat_eq_iff {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    BitVec.ofNat 32 x = BitVec.ofNat 32 y ↔ x = y := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; rwa [toNat_ofNat_lt hx, toNat_ofNat_lt hy] at this
  · intro h; rw [h]

theorem withSafari_apply (m : Mem) (s : SafariState) (x : W) :
    withSafari m s x =
      if x = BitVec.ofNat 32 sym_gNumSafariBalls then BitVec.ofNat 8 s.balls
      else if x = BitVec.ofNat 32 (structPtr m + 0x7c) then BitVec.ofNat 8 s.factor
      else if x = BitVec.ofNat 32 (structPtr m + 0x7b) then BitVec.ofNat 8 s.escape
      else if x = BitVec.ofNat 32 (structPtr m + 0x7a) then BitVec.ofNat 8 s.bait
      else if x = BitVec.ofNat 32 (structPtr m + 0x79) then BitVec.ofNat 8 s.rock
      else m x := rfl

/-- The heap's end; every fixed RAM variable the proofs read lies above it. -/
def heapEnd : Nat := sym_gHeap + 0x1C000

theorem heapEnd_val : heapEnd = 0x0201C000 := rfl
theorem gHeap_val : sym_gHeap = 0x02000000 := rfl

theorem ofNat_ne {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (h : x ≠ y) :
    BitVec.ofNat 32 x ≠ BitVec.ofNat 32 y := fun e => h ((ofNat_eq_iff hx hy).mp e)

theorem nsb_val : sym_gNumSafariBalls = 0x02039994 := rfl

theorem withSafari_other (m : Mem) (s : SafariState) {x : Nat} (hx : x < 2 ^ 32)
    (hP : structPtr m + 0x100 ≤ heapEnd) (hh : heapEnd ≤ x) (hb : x ≠ sym_gNumSafariBalls) :
    withSafari m s (BitVec.ofNat 32 x) = m (BitVec.ofNat 32 x) := by
  rw [heapEnd_val] at hP hh
  rw [nsb_val] at hb
  have n1 := ofNat_ne hx (show 0x02039994 < 2 ^ 32 by omega) hb
  have n2 := ofNat_ne hx (show structPtr m + 0x7c < 2 ^ 32 by omega)
    (by omega)
  have n3 := ofNat_ne hx (show structPtr m + 0x7b < 2 ^ 32 by omega)
    (by omega)
  have n4 := ofNat_ne hx (show structPtr m + 0x7a < 2 ^ 32 by omega)
    (by omega)
  have n5 := ofNat_ne hx (show structPtr m + 0x79 < 2 ^ 32 by omega)
    (by omega)
  rw [withSafari_apply, nsb_val, if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_neg n5]

theorem readN_withSafari_abs (m : Mem) (s : SafariState) {x n : Nat} (hn : sizeOK n)
    (hx : x + n ≤ 2 ^ 32) (hP : structPtr m + 0x100 ≤ heapEnd) (hh : heapEnd ≤ x)
    (hb : x + n ≤ sym_gNumSafariBalls ∨ sym_gNumSafariBalls < x) :
    readN (withSafari m s) (BitVec.ofNat 32 x) n = readN m (BitVec.ofNat 32 x) n := by
  apply readN_congr _ _ hn
  intro j hj
  rw [← BitVec.ofNat_add]
  exact withSafari_other m s (by omega) hP (by omega) (by omega)

theorem withSafari_fields (m : Mem) (s : SafariState) (hP0 : sym_gHeap ≤ structPtr m)
    (hP : structPtr m + 0x100 ≤ heapEnd) :
    withSafari m s (BitVec.ofNat 32 sym_gNumSafariBalls) = BitVec.ofNat 8 s.balls ∧
    withSafari m s (BitVec.ofNat 32 (structPtr m + 0x7c)) = BitVec.ofNat 8 s.factor ∧
    withSafari m s (BitVec.ofNat 32 (structPtr m + 0x7b)) = BitVec.ofNat 8 s.escape ∧
    withSafari m s (BitVec.ofNat 32 (structPtr m + 0x7a)) = BitVec.ofNat 8 s.bait ∧
    withSafari m s (BitVec.ofNat 32 (structPtr m + 0x79)) = BitVec.ofNat 8 s.rock := by
  rw [heapEnd_val] at hP; rw [gHeap_val] at hP0
  have l : ∀ k, k ≤ 0x7c → structPtr m + k < 2 ^ 32 := fun k hk => by omega
  have nb : 0x02039994 < 2 ^ 32 := by omega
  have nf : ∀ k, k < 0x7c → BitVec.ofNat 32 (structPtr m + k) ≠ BitVec.ofNat 32 (structPtr m + 0x7c) :=
    fun k hk => ofNat_ne (l k (by omega)) (l 0x7c (by omega)) (by omega)
  have ne : ∀ k, k < 0x7b → BitVec.ofNat 32 (structPtr m + k) ≠ BitVec.ofNat 32 (structPtr m + 0x7b) :=
    fun k hk => ofNat_ne (l k (by omega)) (l 0x7b (by omega)) (by omega)
  have nt : ∀ k, k < 0x7a → BitVec.ofNat 32 (structPtr m + k) ≠ BitVec.ofNat 32 (structPtr m + 0x7a) :=
    fun k hk => ofNat_ne (l k (by omega)) (l 0x7a (by omega)) (by omega)
  have nn : ∀ k, k ≤ 0x7c → BitVec.ofNat 32 (structPtr m + k) ≠ BitVec.ofNat 32 0x02039994 :=
    fun k hk => ofNat_ne (l k hk) nb (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [withSafari_apply, nsb_val]
  · rw [if_pos rfl]
  · rw [if_neg (nn 0x7c (by omega)), if_pos rfl]
  · rw [if_neg (nn 0x7b (by omega)), if_neg (nf 0x7b (by omega)), if_pos rfl]
  · rw [if_neg (nn 0x7a (by omega)), if_neg (nf 0x7a (by omega)), if_neg (ne 0x7a (by omega)),
      if_pos rfl]
  · rw [if_neg (nn 0x79 (by omega)), if_neg (nf 0x79 (by omega)), if_neg (ne 0x79 (by omega)),
      if_neg (nt 0x79 (by omega)), if_pos rfl]

theorem setWidth_ofNat8 {v : Nat} (h : v < 256) :
    (BitVec.ofNat 8 v).setWidth 32 = BitVec.ofNat 32 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-! ## The abstract start state describes the concrete one -/

theorem rhoOf_draw (st : State) (s : SafariState) (M : Nat) (ds : List Nat) (i : Nat) :
    rhoOf st s M ds (sD + i) = BitVec.ofNat 32 (ds.getD i 0) := by
  simp only [rhoOf, sP, sS, sR, sF, sB, sFa, sE, sBt, sRk, sM, sD]
  simp only [show 10 + i ≠ 0 by omega, show 10 + i ≠ 1 by omega, show 10 + i ≠ 2 by omega,
    show 10 + i ≠ 3 by omega, show 10 + i ≠ 4 by omega, show 10 + i ≠ 5 by omega,
    show 10 + i ≠ 6 by omega, show 10 + i ≠ 7 by omega, show 10 + i ≠ 8 by omega,
    show 10 + i ≠ 9 by omega, ↓reduceIte, Nat.add_sub_cancel_left]

theorem base_at (x : W) (k : Nat) (h : x.toNat + k < 2 ^ 32) :
    x + BitVec.ofInt 32 (Int.ofNat k) = BitVec.ofNat 32 (x.toNat + k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofInt, toNat_ofNat_lt h]
  simp only [Int.ofNat_eq_natCast]
  omega

theorem fieldAV_holds {ρ : Nat → W} {v : Option Nat} {x sym : Nat} (hv : v = none ∨ v = some x)
    (hρ : ρ sym = BitVec.ofNat 32 x) : (fieldAV v sym).Holds ρ (BitVec.ofNat 32 x) := by
  rcases hv with rfl | rfl
  · simp [fieldAV, AV.Holds, hρ]
  · simp [fieldAV, AV.Holds]

theorem readN_one (m : Mem) (a : W) : readN m a 1 = (m a).setWidth 32 := rfl
theorem readN_four (m : Mem) (a : W) : readN m a 4 = rd32 m a := rfl

theorem sizeOK_of_sizeB {n : Nat} (h : sizeB n = true) : sizeOK n := by
  simp only [sizeB, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | h <;> simp [sizeOK, h]

/-- An extra cell of a start state: at a fixed address above the heap, other
than `gNumSafariBalls`, holding its value at the call. -/
def ExtraOK (ρ : Nat → W) (m : Mem) (cl : Cell) : Prop :=
  ∃ x, cl.addr = .abs x ∧ heapEnd ≤ x ∧ x + cl.size ≤ 2 ^ 32 ∧
    (x + cl.size ≤ sym_gNumSafariBalls ∨ sym_gNumSafariBalls < x) ∧
    cl.val.Holds ρ (readN m (BitVec.ofNat 32 x) cl.size)

theorem start_conc {e : Nat} {c : Call} {s : SafariState} {M : Nat} {ds : List Nat}
    {dsyms : List SymInfo} {stops : List Nat} {con : Bool}
    {balls factor escape bait rock : Option Nat} {extra : List Cell}
    (hcall : CallOK e c.st) (hsm : Small s)
    (hb : balls = none ∨ balls = some s.balls) (hf : factor = none ∨ factor = some s.factor)
    (he : escape = none ∨ escape = some s.escape) (hbt : bait = none ∨ bait = some s.bait)
    (hrk : rock = none ∨ rock = some s.rock) (hdl : ∀ d ∈ ds, d < 2 ^ 32)
    (hok : cellsOK (mkCtx dsyms stops con)
      (callState e balls factor escape bait rock extra ds.length) = true)
    (hextra : ∀ cl ∈ extra, ExtraOK (rhoOf c.st s M ds) c.st.ram cl) :
    Conc (mkCtx dsyms stops con) (rhoOf c.st s M ds) []
      (callState e balls factor escape bait rock extra ds.length) (startG c s ds)
      (withSafari c.st.ram s) := by
  obtain ⟨hpc, ⟨hlr, -⟩, -, -, -, -, hp1, hp2, -⟩ := hcall
  obtain ⟨hr1, -, -⟩ := retAddr_facts hlr
  have hp2' : structPtr c.st.ram + 0x100 ≤ heapEnd := hp2
  rw [heapEnd_val] at hp2'
  rw [gHeap_val] at hp1
  have hP : structPtr c.st.ram < 2 ^ 32 := by omega
  obtain ⟨wb, wf, we, wbt, wrk⟩ := withSafari_fields c.st.ram s (by rw [gHeap_val]; exact hp1)
    (by rw [heapEnd_val]; exact hp2')
  obtain ⟨sb, sf, se, sbt, srk⟩ := hsm
  have hρP : rhoOf c.st s M ds sP = BitVec.ofNat 32 (structPtr c.st.ram) := rfl
  have field : ∀ (k v : Nat), k ≤ 0x7c → v < 256 →
      withSafari c.st.ram s (BitVec.ofNat 32 (structPtr c.st.ram + k)) = BitVec.ofNat 8 v →
      readN (withSafari c.st.ram s) ((Addr.base sP (Int.ofNat k)).at (rhoOf c.st s M ds)) 1 =
        BitVec.ofNat 32 v := by
    intro k v hk hv hw
    simp only [Addr.at, hρP]
    rw [base_at _ _ (by rw [toNat_ofNat_lt hP]; omega), toNat_ofNat_lt hP, readN_one, hw,
      setWidth_ofNat8 hv]
  refine ⟨?_, ?_, by simp [callState], by simp [callState], by simp [callState], by simp [callState],
    ?_, ?_, fun a _ => rfl⟩
  · intro j hj
    simp only [callState]
    by_cases h13 : j = 13
    · subst h13; simp only [↓reduceIte, AV.Holds, startG]; simp [rhoOf, sS, sP]
    by_cases h14 : j = 14
    · subst h14; simp only [↓reduceIte, AV.Holds, startG]; simp [rhoOf, sR, sS, sP]; exact hr1.symm
    simp [h13, h14]
  · simp only [callState, AV.Holds, startG]; exact hpc
  · intro cl hcl
    have hok' := List.all_eq_true.mp hok cl hcl
    simp only [Bool.and_eq_true] at hok'
    refine ⟨hok'.1, sizeOK_of_sizeB hok'.2, ?_⟩
    simp only [callState, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hx
    · show (AV.lin sP 1 0).Holds _ (readN (withSafari c.st.ram s) (BitVec.ofNat 32 sym_gBattleStruct) 4)
      rw [readN_withSafari_abs _ _ (by simp [sizeOK]) (by decide) hp2 (by decide) (by decide)]
      simp only [AV.Holds, hρP, structPtr, w32, readN_four]
      simp
    · show (AV.lin sF 1 0).Holds _ (readN (withSafari c.st.ram s) (BitVec.ofNat 32 sym_gBattleTypeFlags) 4)
      rw [readN_withSafari_abs _ _ (by simp [sizeOK]) (by decide) hp2 (by decide) (by decide)]
      simp only [AV.Holds, readN_four]
      simp [rhoOf, sF, sP, sS, sR, w32]
    · show (fieldAV rock sRk).Holds _ (readN (withSafari c.st.ram s) ((Addr.base sP (Int.ofNat 0x79)).at _) 1)
      rw [field 0x79 s.rock (by omega) srk wrk]; exact fieldAV_holds hrk rfl
    · show (fieldAV bait sBt).Holds _ (readN (withSafari c.st.ram s) ((Addr.base sP (Int.ofNat 0x7a)).at _) 1)
      rw [field 0x7a s.bait (by omega) sbt wbt]; exact fieldAV_holds hbt rfl
    · show (fieldAV escape sE).Holds _ (readN (withSafari c.st.ram s) ((Addr.base sP (Int.ofNat 0x7b)).at _) 1)
      rw [field 0x7b s.escape (by omega) se we]; exact fieldAV_holds he rfl
    · show (fieldAV factor sFa).Holds _ (readN (withSafari c.st.ram s) ((Addr.base sP (Int.ofNat 0x7c)).at _) 1)
      rw [field 0x7c s.factor (by omega) sf wf]; exact fieldAV_holds hf rfl
    · show (fieldAV balls sB).Holds _ (readN (withSafari c.st.ram s) (BitVec.ofNat 32 sym_gNumSafariBalls) 1)
      rw [readN_one, wb, setWidth_ofNat8 sb]; exact fieldAV_holds hb rfl
    · obtain ⟨x, hxa, hh, hx2, hxb, hv⟩ := hextra cl hx
      show cl.val.Holds _ (readN (withSafari c.st.ram s) (cl.addr.at _) cl.size)
      rw [hxa]; simp only [Addr.at]
      rw [readN_withSafari_abs _ _ (sizeOK_of_sizeB hok'.2) hx2 hp2 hh hxb]
      exact hv
  · simp only [startG, callState, List.map_map, List.append_nil]
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, Function.comp, rhoOf_draw]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
      toNat_ofNat_lt (hdl _ (List.getElem_mem h1))]

/-! ## Running a routine -/

theorem stop_of_stopped {cx : ExCtx} {ρ : Nat → W} {rest : List Nat} {B : AState} {g : GState}
    {ram0 : Mem} (hc : Conc cx ρ rest B g ram0) (hst : stopped cx B.pc = true)
    {stop : W → Bool} (hR : stop (ρ cx.ret) = true)
    (hS : ∀ w : W, cx.stops.contains w.toNat = true → stop w = true) : stop g.cpu.pc = true := by
  have hpc := hc.pc
  show stop (g.cpu.r 15) = true
  unfold stopped at hst
  split at hst
  · rename_i j hB
    rw [hB] at hpc; simp only [AV.Holds] at hpc
    simp only [decide_eq_true_eq] at hst; subst hst
    rw [hpc]; simpa using hR
  · rename_i w hB
    rw [hB] at hpc; simp only [AV.Holds] at hpc
    rw [hpc]; exact hS w hst
  · simp at hst

/-- A checked symbolic run of a routine gives the concrete run of `runCall`. -/
theorem routine_run (cfg : Cfg) (rom : Mem) (hfp : FpMatches rom) {c : Call} {s : SafariState}
    {ds : List Nat} {M : Nat} {dsyms : List SymInfo} {stops : List Nat} {e : Nat}
    {balls factor escape bait rock : Option Nat} {extra : List Cell}
    (hcall : CallOK e c.st) (hsm : Small s) (hM : 1 ≤ M ∧ M ≤ 65535)
    (hb : balls = none ∨ balls = some s.balls) (hf : factor = none ∨ factor = some s.factor)
    (he : escape = none ∨ escape = some s.escape) (hbt : bait = none ∨ bait = some s.bait)
    (hrk : rock = none ∨ rock = some s.rock)
    (hds : DrawsSat dsyms ds) (hdl : ∀ d ∈ ds, d < 2 ^ 32)
    (hextra : ∀ cl ∈ extra, ExtraOK (rhoOf c.st s M ds) c.st.ram cl)
    {stop : W → Bool} (hstopA : ∀ pc, allowed pc = true → stop pc = false)
    (hstopR : stop (retAddr c.st) = true)
    (hstopS : ∀ w : W, stops.contains w.toNat = true → stop w = true)
    {check : AState → Bool}
    (hok : runOK (mkCtx dsyms stops true,
      callState e balls factor escape bait rock extra ds.length) check = true) :
    ∃ B g', check B = true ∧ runCall cfg rom c s ds stop = .stopped g' ∧
      Conc (mkCtx dsyms stops true) (rhoOf c.st s M ds) [] B g' (withSafari c.st.ram s) := by
  unfold runOK at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hcells, hrun⟩ := hok
  split at hrun
  · rename_i B n har
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrun
    obtain ⟨hn, hchk⟩ := hrun
    have hs := rhoOf_sat (stops := stops) (con := true) hcall hsm hM hds
    have hc0 := start_conc (M := M) hcall hsm hb hf he hbt hrk hdl hcells hextra
    have hrom := romOK_of_fp hfp (cx := mkCtx dsyms stops true) rfl
    obtain ⟨g', ⟨m, hm, hR⟩, hc, hst⟩ := arun_sound cfg rom c.junk hs hrom rfl
      (fun _ => contracts_ok cfg rom c.junk (romOK_of_fp hfp rfl)) fuelA _ _ B n hc0 har
    refine ⟨B, g', hchk, ?_, hc⟩
    rw [runCall_eq]
    exact grun_of_reach hstopA hR (stop_of_stopped hc hst hstopR hstopS) fuel (by omega)
  · simp at hrun

/-! ## Reading results back -/

theorem cellOf_holds {cx : ExCtx} {ρ : Nat → W} {rest : List Nat} {B : AState} {g : GState}
    {ram0 : Mem} (hc : Conc cx ρ rest B g ram0) {a : Addr} {n : Nat} {v : AV}
    (h : cellOf B a n = some v) : v.Holds ρ (readN g.cpu.ram (a.at ρ) n) := by
  unfold cellOf at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨cl, hf, rfl⟩ := h
  have hmem := List.mem_of_find?_eq_some hf
  have hp := List.find?_some hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨-, -, hv⟩ := hc.cells cl hmem
  rw [hp.1, hp.2] at hv
  exact hv

/-- The value an exactly known abstract value stands for. -/
def AV.exact (ρ : Nat → W) : AV → Option W
  | .val w => some w
  | .lin i k off => some (k * ρ i + off)
  | _ => none

theorem holds_exact {ρ : Nat → W} {v : AV} {x w : W} (h : v.Holds ρ x) (he : v.exact ρ = some w) :
    x = w := by
  cases v <;> simp_all [AV.exact, AV.Holds]

theorem toNat_setWidth8 (b : BitVec 8) : (b.setWidth 32).toNat = b.toNat := by
  simp only [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le b.isLt (by decide))

theorem w32_of_cell {cx : ExCtx} {ρ : Nat → W} {rest : List Nat} {B : AState} {g : GState}
    {ram0 : Mem} (hc : Conc cx ρ rest B g ram0) {x : Nat} {v : AV} {w : W}
    (h : cellOf B (.abs x) 4 = some v) (he : v.exact ρ = some w) : w32 g.cpu.ram x = w.toNat := by
  have := holds_exact (cellOf_holds hc h) he
  simp only [Addr.at, readN_four] at this
  simp only [w32, this]

theorem b8_of_cell {cx : ExCtx} {ρ : Nat → W} {rest : List Nat} {B : AState} {g : GState}
    {ram0 : Mem} (hc : Conc cx ρ rest B g ram0) {a : Addr} {x : Nat} (hx : a.at ρ = BitVec.ofNat 32 x)
    {v : AV} {w : W} (h : cellOf B a 1 = some v) (he : v.exact ρ = some w) :
    b8 g.cpu.ram x = w.toNat := by
  have := holds_exact (cellOf_holds hc h) he
  rw [hx, readN_one] at this
  simp only [b8, ← this, toNat_setWidth8]

theorem safari_decode {cx : ExCtx} {ρ : Nat → W} {rest : List Nat} {B : AState} {g : GState}
    {ram0 : Mem} (hc : Conc cx ρ rest B g ram0) {vb vf ve vbt vrk : AV}
    (h : safariIs B vb vf ve vbt vrk = true) (hP : (ρ sP).toNat + 0x7c < 2 ^ 32)
    {wb wf we wbt wrk : W} (eb : vb.exact ρ = some wb) (ef : vf.exact ρ = some wf)
    (ee : ve.exact ρ = some we) (ebt : vbt.exact ρ = some wbt) (erk : vrk.exact ρ = some wrk) :
    safariOf g.cpu.ram = ⟨wb.toNat, wf.toNat, we.toNat, wbt.toNat, wrk.toNat⟩ := by
  simp only [safariIs, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hb, hf⟩, he⟩, hbt⟩, hrk⟩, hP'⟩ := h
  have hptr : structPtr g.cpu.ram = (ρ sP).toNat := by
    rw [structPtr, w32_of_cell hc hP' (w := ρ sP) (by simp [AV.exact])]
  have at_ : ∀ k : Nat, k ≤ 0x7c →
      (Addr.base sP (Int.ofNat k)).at ρ = BitVec.ofNat 32 ((ρ sP).toNat + k) :=
    fun k hk => base_at _ _ (by omega)
  simp only [safariOf, hptr, offFactor, offEscape, offBait, offRock]
  rw [b8_of_cell hc rfl hb eb, b8_of_cell hc (at_ 0x7c (by omega)) hf ef,
    b8_of_cell hc (at_ 0x7b (by omega)) he ee, b8_of_cell hc (at_ 0x7a (by omega)) hbt ebt,
    b8_of_cell hc (at_ 0x79 (by omega)) hrk erk]

end SafariRom.Sym
