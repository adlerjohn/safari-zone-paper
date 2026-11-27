import SafariRom.Proof.MemOps

/-!
# Runs of the GBA layer through allowed addresses
-/

set_option linter.unusedSimpArgs false

namespace SafariRom.Sym

open Thumb Gba

/-- Addresses the verified runs execute at: the verified code and the
intercepted entries. -/
def allowed (pc : W) : Bool :=
  pc.toNat = sym_Random || pc.toNat = sym_GetMonData2 ||
    codeRegions.any fun p => decide (p.1 ≤ pc.toNat ∧ pc.toNat < p.1 + p.2)

/-- `n` steps of the GBA layer, each from an allowed address. -/
inductive Reach (cfg : Cfg) (rom : Mem) (junk : Nat → Junk) : GState → Nat → GState → Prop
  | refl (g : GState) : Reach cfg rom junk g 0 g
  | step {g g' g'' : GState} {n : Nat} : allowed g.cpu.pc = true →
      gbaStep cfg rom junk g = .ok g' → Reach cfg rom junk g' n g'' → Reach cfg rom junk g (n + 1) g''

section
variable {cfg : Cfg} {rom : Mem} {junk : Nat → Junk}

theorem Reach.trans {g g' g'' : GState} {n m : Nat} (h₁ : Reach cfg rom junk g n g')
    (h₂ : Reach cfg rom junk g' m g'') : Reach cfg rom junk g (n + m) g'' := by
  induction h₁ with
  | refl => simpa using h₂
  | step ha hs _ ih => rw [Nat.add_right_comm]; exact .step ha hs (ih h₂)

theorem Reach.one {g g' : GState} (ha : allowed g.cpu.pc = true)
    (hs : gbaStep cfg rom junk g = .ok g') : Reach cfg rom junk g 1 g' :=
  .step ha hs (.refl _)

/-- At most `k` steps. -/
def ReachLe (cfg : Cfg) (rom : Mem) (junk : Nat → Junk) (g : GState) (k : Nat) (g' : GState) : Prop :=
  ∃ n ≤ k, Reach cfg rom junk g n g'

theorem ReachLe.trans {g g' g'' : GState} {k l : Nat} (h₁ : ReachLe cfg rom junk g k g')
    (h₂ : ReachLe cfg rom junk g' l g'') : ReachLe cfg rom junk g (l + k) g'' := by
  obtain ⟨n, hn, h₁⟩ := h₁
  obtain ⟨m, hm, h₂⟩ := h₂
  exact ⟨n + m, by omega, h₁.trans h₂⟩

theorem ReachLe.refl (g : GState) : ReachLe cfg rom junk g 0 g := ⟨0, Nat.le_refl _, .refl g⟩

/-- A run reaching a stop through allowed addresses stops there. -/
theorem grun_of_reach {stop : W → Bool} (hstop : ∀ pc, allowed pc = true → stop pc = false)
    {g g' : GState} {n : Nat} (hR : Reach cfg rom junk g n g') (hfin : stop g'.cpu.pc = true) :
    ∀ fuel, n ≤ fuel → grun cfg rom junk stop fuel g = .stopped g' := by
  induction hR with
  | refl g =>
    intro fuel _
    cases fuel <;> simp [grun, hfin]
  | step ha hs _ ih =>
    intro fuel hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [grun, hstop _ ha, hs, Bool.false_eq_true, ite_false]
    exact ih hfin f (by omega)

end

end SafariRom.Sym
