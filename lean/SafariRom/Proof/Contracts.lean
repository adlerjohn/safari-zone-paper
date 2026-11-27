import SafariRom.Proof.Run
import SafariRom.SymContracts
import Std.Tactic.BVDecide

/-!
# The contracts for the library division routines

`contracts_ok`: the contracts the executor applies at calls to `__umodsi3` and
to the maxHP `__divsi3` call hold for the ROM's code. Each contract instance
is checked by running the executor on the callee with contracts switched off
(`checkUmod`, `checkDiv`, by `native_decide`), from a state whose callee-saved
registers, stack pointer and return address are symbols; `arun_sound` turns
each run into a run of the GBA layer.
-/

set_option linter.unusedSimpArgs false

namespace SafariRom.Sym

open Thumb Gba

theorem checkUmod_ok : checkUmod () = true := by native_decide

theorem checkDiv_ok : checkDiv () = true := by native_decide

/-- Symbol values for a callee run: `S = sp`, `L = lr - 1`, `T_j = r_(j+4)`. -/
def calleeRho (g : GState) : Nat → W := fun i =>
  if i = 0 then g.cpu.r 13 else if i = 1 then g.cpu.r 14 - 1
  else if 2 ≤ i ∧ i ≤ 9 then g.cpu.r (reg (i + 2)) else 0

theorem any_sat (w : W) : SymInfo.any.Sat w := by
  refine ⟨Nat.zero_le _, ?_, Nat.mod_one _, fun m k h => by simp [SymInfo.any] at h, by simp [SymInfo.any]⟩
  have := w.isLt; simp [SymInfo.any]; omega

theorem calleeCtx_sym (i : Nat) (h : 2 ≤ i) : calleeCtx.sym i = SymInfo.any := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
  simp only [ExCtx.sym, calleeCtx, calleeSyms, List.getD_eq_getElem?_getD, List.cons_append,
    List.nil_append, List.getElem?_cons_succ, List.getElem?_replicate]
  split <;> rfl

theorem lr_facts {x : W} (h : x.getLsbD 0 = true) :
    x - 1#32 + 1#32 = x ∧ x - 1#32 = x &&& ~~~1#32 ∧ (x - 1).toNat % 2 = 0 ∧
      (x - 1).toNat ≤ 2 ^ 32 - 2 := by
  have : x.toNat % 2 = 1 := by simpa [BitVec.getLsbD, Nat.testBit, Nat.and_comm] using h
  refine ⟨by bv_omega, by bv_decide, ?_, ?_⟩
  · have := x.isLt; rw [BitVec.toNat_sub]; simp; omega
  · have := x.isLt; rw [BitVec.toNat_sub]; simp; omega

theorem calleeRho_sat {g : GState} {e : Nat} (hpre : CallPre g e) : Sat calleeCtx (calleeRho g) := by
  obtain ⟨-, hlr, hal, hlo, hhi⟩ := hpre
  obtain ⟨-, -, hev, hle⟩ := lr_facts hlr
  intro i
  by_cases h0 : i = 0
  · subst h0
    simp only [ExCtx.sym, calleeCtx, calleeSyms, calleeRho, List.getD_eq_getElem?_getD,
      List.cons_append, List.getElem?_cons_zero, Option.getD_some, ↓reduceIte, SymInfo.Sat]
    exact ⟨hlo, hhi, hal, fun m k h => by simp at h, by simp⟩
  by_cases h1 : i = 1
  · subst h1
    simp only [ExCtx.sym, calleeCtx, calleeSyms, calleeRho, List.getD_eq_getElem?_getD,
      List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      Nat.one_ne_zero, ↓reduceIte, SymInfo.Sat]
    exact ⟨Nat.zero_le _, hle, hev, fun m k h => by simp at h, by simp⟩
  rw [calleeCtx_sym i (by omega)]; exact any_sat _

theorem reg_val (j : Fin 16) : reg j.val = j := by
  apply Fin.ext; simp [reg, Nat.mod_eq_of_lt j.isLt]

/-- The callee's start state describes the concrete call. -/
theorem calleeState_conc {g : GState} {e r0 r1 : Nat} (hpre : CallPre g e)
    (h0 : g.cpu.r 0 = BitVec.ofNat 32 r0) (h1 : g.cpu.r 1 = BitVec.ofNat 32 r1) :
    Conc calleeCtx (calleeRho g) g.draws (calleeState e r0 r1) g g.cpu.ram := by
  obtain ⟨hpc, hlr, -⟩ := hpre
  obtain ⟨hl, -⟩ := lr_facts hlr
  refine ⟨?_, ?_, by simp [calleeState], by simp [calleeState], by simp [calleeState],
    by simp [calleeState], by simp [calleeState], by simp [calleeState], by simp [calleeState]⟩
  · intro j hj
    simp only [calleeState]
    by_cases e0 : j = 0
    · subst e0; simp [ofN, AV.Holds, h0]
    by_cases e1 : j = 1
    · subst e1; simp [ofN, AV.Holds, h1]
    simp only [e0, e1, ↓reduceIte]
    by_cases e4 : 4 ≤ j.val ∧ j.val ≤ 11
    · simp only [e4, and_self, ↓reduceIte, AV.Holds, calleeRho]
      have n0 : j.val - 2 ≠ 0 := by omega
      have n1 : j.val - 2 ≠ 1 := by omega
      have n2 : 2 ≤ j.val - 2 ∧ j.val - 2 ≤ 9 := by omega
      simp only [n0, n1, n2, and_self, ↓reduceIte, show j.val - 2 + 2 = j.val by omega, reg_val]
      simp
    simp only [e4, ↓reduceIte]
    by_cases e13 : j = 13
    · subst e13; simp [AV.Holds, calleeRho]
    by_cases e14 : j = 14
    · subst e14; simp [AV.Holds, calleeRho, hl]
    simp [e13, e14, AV.Holds]
  · simp only [calleeState, ofN, AV.Holds]; exact hpc

/-- What a successful callee check says. -/
theorem calleeOK_spec {e r0 r1 res : Nat} (h : calleeOK e r0 r1 res = true) :
    ∃ B n, arun calleeCtx 2000 (calleeState e r0 r1) = some (B, n) ∧ n ≤ contractSteps ∧
      B.pc = .lin 1 1 0 ∧ B.regs 0 = ofN res ∧
      (∀ j < 8, B.regs (reg (j + 4)) = .lin (j + 2) 1 0) ∧
      B.regs 13 = .lin 0 1 0 ∧ B.regs 14 = .lin 1 1 1 ∧ (∀ w ∈ B.ws, stackScratch w = true) ∧
      B.draws = [] := by
  unfold calleeOK at h
  split at h
  · rename_i B n hr
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      List.isEmpty_iff] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hn, hpc⟩, h0⟩, hregs⟩, h13⟩, h14⟩, hws⟩, hd⟩ := h
    exact ⟨B, n, hr, hn, hpc, h0, hregs, h13, h14, hws, hd⟩
  · simp at h

theorem stackScratch_mem {ρ : Nat → W} {w : Win} (h : stackScratch w = true) {a : W}
    (ha : w.Mem ρ a) : (ρ 0).toNat - 4 ≤ a.toNat ∧ a.toNat < (ρ 0).toNat := by
  unfold stackScratch at h
  split at h
  · rename_i lo hi
    simp only [decide_eq_true_eq] at h
    simp only [Win.Mem] at ha
    omega
  · simp at h

/-- A checked callee meets the contract postcondition. -/
theorem callee_sound (cfg : Cfg) (rom : Mem) (junk : Nat → Junk) (hrom : RomOK calleeCtx rom)
    {g : GState} {e r0 r1 res : Nat} (hpre : CallPre g e)
    (h0 : g.cpu.r 0 = BitVec.ofNat 32 r0) (h1 : g.cpu.r 1 = BitVec.ofNat 32 r1)
    (hok : calleeOK e r0 r1 res = true) :
    ∃ n ≤ contractSteps, ∃ g', Reach cfg rom junk g n g' ∧ CallPost g g' (BitVec.ofNat 32 res) := by
  obtain ⟨B, n, hrun, hn, hpc, hr0, hregs, h13, h14, hws, hd⟩ := calleeOK_spec hok
  have hs := calleeRho_sat hpre
  obtain ⟨g', ⟨m, hm, hR⟩, hc, -⟩ := arun_sound (rest := g.draws) (ram0 := g.cpu.ram) cfg rom junk hs
    hrom rfl (by simp [calleeCtx]) 2000 _ g B n (calleeState_conc hpre h0 h1) hrun
  obtain ⟨-, hlr, -⟩ := hpre
  obtain ⟨hl1, hl2, -⟩ := lr_facts hlr
  refine ⟨m, by omega, g', hR, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hc.regs 0 (by decide); rw [hr0] at this; exact this
  · have := hc.pc; rw [hpc] at this; simp only [AV.Holds, calleeRho] at this
    simp at this; rw [this, hl2]; rfl
  · intro j hj4 hj11
    have := hc.regs j (by intro e; rw [e] at hj11; exact absurd hj11 (by decide))
    have hj := hregs (j.val - 4) (by omega)
    rw [show j.val - 4 + 4 = j.val by omega, reg_val] at hj
    rw [hj] at this; simp only [AV.Holds, calleeRho] at this
    have n0 : j.val - 4 + 2 ≠ 0 := by omega
    have n1 : j.val - 4 + 2 ≠ 1 := by omega
    have n2 : 2 ≤ j.val - 4 + 2 ∧ j.val - 4 + 2 ≤ 9 := by omega
    simp only [n0, n1, n2, and_self, ↓reduceIte, show j.val - 4 + 2 + 2 = j.val by omega,
      reg_val] at this
    simpa using this
  · have := hc.regs 13 (by decide); rw [h13] at this; simpa [AV.Holds, calleeRho] using this
  · have := hc.regs 14 (by decide); rw [h14] at this; simp [AV.Holds, calleeRho] at this
    rw [this, hl1]
  · intro a ha
    apply hc.frame
    intro w hw hm
    have := stackScratch_mem (hws w hw) hm
    simp only [calleeRho, ↓reduceIte] at this
    exact ha this
  · rw [hc.draws, hd]; rfl

/-- The contracts hold whenever the ROM matches the footprint. -/
theorem contracts_ok (cfg : Cfg) (rom : Mem) (junk : Nat → Junk) (hrom : RomOK calleeCtx rom) :
    ContractsOK cfg rom junk divAs := by
  constructor
  · intro g x m hpre h0 hx h1 hm
    apply callee_sound cfg rom junk hrom hpre h0 h1
    have := checkUmod_ok
    simp only [checkUmod, List.all_eq_true, List.mem_cons, List.mem_range, List.not_mem_nil,
      or_false] at this
    exact this m hm x hx
  · intro g ka M hpre hka hM1 hM2 h0 h1
    have h0' : g.cpu.r 0 = BitVec.ofNat 32 (ka.toNat * (M.toNat - 1 + 1)) := by
      rw [h0, show M.toNat - 1 + 1 = M.toNat by omega]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]
    have h1' : g.cpu.r 1 = BitVec.ofNat 32 (3 * (M.toNat - 1 + 1)) := by
      rw [h1, show M.toNat - 1 + 1 = M.toNat by omega]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]
    apply callee_sound cfg rom junk hrom hpre h0' h1'
    have := checkDiv_ok
    simp only [checkDiv, List.all_eq_true, List.mem_range] at this
    exact this ka.toNat (by simpa using hka) (M.toNat - 1) (by omega)

end SafariRom.Sym
