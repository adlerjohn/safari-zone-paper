import SafariRom.Sym

/-!
# Facts about `Thumb.exec` used by the executor's soundness proof

For the instructions the executor treats as non-memory: the result does not
depend on RAM, ROM or (except `mul`'s carry) the configuration; it depends only
on the registers in `regsRead`, `pc` and the flags; and it changes no register
outside `regsWritten` and `pc`.
-/

set_option linter.unusedSimpArgs false

namespace SafariRom.Sym

open Thumb

@[simp] theorem State.set_r (s : State) (i j : Fin 16) (x : W) :
    (s.set i x).r j = if j = i then x else s.r j := rfl
@[simp] theorem State.set_n (s : State) (i : Fin 16) (x : W) : (s.set i x).n = s.n := rfl
@[simp] theorem State.set_z (s : State) (i : Fin 16) (x : W) : (s.set i x).z = s.z := rfl
@[simp] theorem State.set_c (s : State) (i : Fin 16) (x : W) : (s.set i x).c = s.c := rfl
@[simp] theorem State.set_v (s : State) (i : Fin 16) (x : W) : (s.set i x).v = s.v := rfl
@[simp] theorem State.set_ram (s : State) (i : Fin 16) (x : W) : (s.set i x).ram = s.ram := rfl
@[simp] theorem State.setNZ_r (s : State) (x : W) : (s.setNZ x).r = s.r := rfl
@[simp] theorem State.setNZ_n (s : State) (x : W) : (s.setNZ x).n = x.msb := rfl
@[simp] theorem State.setNZ_z (s : State) (x : W) : (s.setNZ x).z = (x == 0) := rfl
@[simp] theorem State.setNZ_c (s : State) (x : W) : (s.setNZ x).c = s.c := rfl
@[simp] theorem State.setNZ_v (s : State) (x : W) : (s.setNZ x).v = s.v := rfl
@[simp] theorem State.setNZ_ram (s : State) (x : W) : (s.setNZ x).ram = s.ram := rfl
@[simp] theorem State.setNZCV_r (s : State) (x : W) (c v : Bool) : (s.setNZCV x c v).r = s.r := rfl
@[simp] theorem State.setNZCV_n (s : State) (x : W) (c v : Bool) : (s.setNZCV x c v).n = x.msb := rfl
@[simp] theorem State.setNZCV_z (s : State) (x : W) (c v : Bool) : (s.setNZCV x c v).z = (x == 0) := rfl
@[simp] theorem State.setNZCV_c (s : State) (x : W) (c v : Bool) : (s.setNZCV x c v).c = c := rfl
@[simp] theorem State.setNZCV_v (s : State) (x : W) (c v : Bool) : (s.setNZCV x c v).v = v := rfl
@[simp] theorem State.setNZCV_ram (s : State) (x : W) (c v : Bool) :
    (s.setNZCV x c v).ram = s.ram := rfl

def obsR (Wr : List (Fin 16)) : StepResult → Option (W × Bool × Bool × Bool × Bool × List W)
  | .ok s => some (s.r 15, s.n, s.z, s.c, s.v, Wr.map s.r)
  | _ => none

theorem Cond.holds_congr (c : Cond) {s t : State} (hn : s.n = t.n) (hz : s.z = t.z)
    (hc : s.c = t.c) (hv : s.v = t.v) : c.holds s = c.holds t := by
  cases c <;> simp [Cond.holds, hn, hz, hc, hv]

theorem exec_local (cfg : Cfg) (rom : Mem) (s t : State) (i : Instr) (hi : nonMem i = true)
    (hr : ∀ j ∈ regsRead i, s.r j = t.r j) (hpc : s.r 15 = t.r 15)
    (hn : s.n = t.n) (hz : s.z = t.z) (hc : s.c = t.c) (hv : s.v = t.v) :
    obsR (regsWritten i) (exec cfg rom s i) = obsR (regsWritten i) (exec cfg rom t i) := by
  have hrv : ∀ j ∈ regsRead i, s.rv j = t.rv j := fun j hj => by
    simp only [State.rv]; split <;> simp_all
  cases i with
  | alu op rd rs =>
    cases op <;>
    simp only [regsRead, List.mem_cons, List.mem_singleton, forall_eq_or_imp, forall_eq,
      List.not_mem_nil, false_imp_iff, imp_false, implies_true, and_true] at hrv <;>
    simp [exec, obsR, State.pc, hrv, hc, hpc, hn, hz, hv, regsWritten]
  | imm8 op rd imm =>
    rcases op with _ | _ | _ | op <;>
    simp only [regsRead, List.mem_cons, List.mem_singleton, forall_eq_or_imp, forall_eq,
      List.not_mem_nil, false_imp_iff, imp_false, implies_true, and_true] at hrv <;>
    simp [exec, obsR, State.pc, hrv, hc, hpc, hn, hz, hv, regsWritten]
  | addSub sub rd rs op2 =>
    cases op2 <;>
    simp only [regsRead, List.mem_cons, List.mem_singleton, forall_eq_or_imp, forall_eq,
      List.not_mem_nil, false_imp_iff, imp_false, implies_true, and_true] at hrv <;>
    simp [exec, obsR, State.pc, offVal, hrv, hc, hpc, hn, hz, hv, regsWritten]
  | hiAdd rd rs | hiMov rd rs | bx rs =>
    simp only [regsRead, List.mem_cons, List.mem_singleton, forall_eq_or_imp, forall_eq,
      List.not_mem_nil, false_imp_iff, imp_false, implies_true, and_true] at hrv
    simp only [exec, hrv]
    split <;> rename_i h <;> simp [obsR, State.pc, hc, hpc, hn, hz, hv, regsWritten, h]
  | addr sp rd off =>
    cases sp <;> simp [exec, obsR, State.pc, hc, hpc, hn, hz, hv, regsWritten, regsRead] at hr ⊢
    simp [hr]
  | addSp neg off =>
    simp [regsRead] at hr
    simp [exec, obsR, State.pc, hr, hc, hpc, hn, hz, hv, regsWritten]
  | bcond cnd off =>
    simp only [exec, Cond.holds_congr cnd hn hz hc hv]
    split <;> simp [obsR, State.pc, hc, hpc, hn, hz, hv, regsWritten]
  | blLo off =>
    simp [regsRead] at hr
    simp only [exec, hr]
    split <;> simp [obsR, State.pc, hr, hc, hpc, hn, hz, hv, regsWritten]
  | _ =>
    simp only [regsRead, List.mem_cons, List.mem_singleton, forall_eq_or_imp, forall_eq,
      List.not_mem_nil, false_imp_iff, imp_false, implies_true, and_true] at hrv <;>
    simp [exec, obsR, State.pc, hrv, hc, hpc, hn, hz, hv, regsWritten, nonMem] at hi ⊢

theorem exec_indep (cfg cfg' : Cfg) (rom rom' : Mem) (s : State) (i : Instr)
    (hi : nonMem i = true) (hm : isMul i = false) :
    exec cfg rom s i = exec cfg' rom' s i := by
  cases i with
  | alu op rd rs => cases op <;> simp_all [exec, isMul]
  | _ => simp_all [exec, nonMem]

theorem exec_frame (cfg : Cfg) (rom : Mem) (s s' : State) (i : Instr) (hi : nonMem i = true)
    (h : exec cfg rom s i = .ok s') :
    (∀ j, j ∉ regsWritten i → j ≠ 15 → s'.r j = s.r j) ∧ s'.ram = s.ram := by
  cases i with
  | alu op rd rs =>
    cases op <;> simp [exec] at h <;> subst h <;>
      refine ⟨fun j hj h15 => ?_, rfl⟩ <;> simp_all [regsWritten]
  | imm8 op rd imm =>
    rcases op with _ | _ | _ | op <;> simp [exec] at h <;> subst h <;>
      refine ⟨fun j hj h15 => ?_, rfl⟩ <;> simp_all [regsWritten]
  | hiAdd rd rs | hiMov rd rs =>
    simp only [exec] at h
    split at h <;> simp at h <;> subst h <;>
      refine ⟨fun j hj h15 => ?_, rfl⟩ <;> simp_all [regsWritten]
  | bx rs =>
    simp only [exec] at h
    split at h <;> simp at h; subst h; exact ⟨fun j _ h15 => by simp [h15], rfl⟩
  | bcond cnd off =>
    simp only [exec] at h
    split at h <;> simp at h <;> subst h <;> exact ⟨fun j _ h15 => by simp [h15], rfl⟩
  | blLo off =>
    simp only [exec] at h
    split at h <;> simp at h; subst h
    exact ⟨fun j hj h15 => by simp_all [regsWritten], rfl⟩
  | addSub sub rd rs op2 =>
    simp [exec] at h; subst h; exact ⟨fun j hj h15 => by simp_all [regsWritten], rfl⟩
  | _ =>
    simp [exec, nonMem] at h hi <;> (try subst h) <;>
      exact ⟨fun j hj h15 => by simp_all [regsWritten], rfl⟩

theorem exec_next (cfg : Cfg) (rom : Mem) (s : State) (i : Instr) (hi : nonMem i = true)
    (hb : branchy i = false) :
    ∃ s', exec cfg rom s i = .ok s' ∧ s'.r 15 = s.r 15 + 2 := by
  cases i with
  | alu op rd rs => cases op <;> simp [exec, State.pc]
  | imm8 op rd imm => rcases op with _ | _ | _ | op <;> simp [exec, State.pc]
  | hiAdd rd rs | hiMov rd rs =>
    simp only [branchy, decide_eq_false_iff_not] at hb
    simp [exec, State.pc, hb]
  | _ => simp_all [exec, State.pc, nonMem, branchy]

end SafariRom.Sym
