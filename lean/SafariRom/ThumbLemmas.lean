import SafariRom.Thumb

/-!
# Basic facts about the Thumb model

* A strict step or run that does not fault is a hardware step or run
  (`step_hw`, `run_strict_hw`): the validation of `stepHW` covers `step`.
* Runs compose (`run_add`).
* The decoder reduces on literal halfwords (examples at the end).
-/

namespace SafariRom.Thumb

theorem step_hw {cfg : Cfg} {rom : Mem} {s : State} {r : StepResult}
    (h : step cfg rom s = r) (hr : ∀ f, r ≠ .fault f) : stepHW cfg rom s = r := by
  unfold step at h
  split at h
  · exact h
  · exact absurd h.symm (hr _)

theorem run_add (f : State → StepResult) (stop : W → Bool) (m n : Nat) (s : State) :
    run f stop (m + n) s =
      match run f stop m s with
      | .outOfFuel s' => run f stop n s'
      | r => r := by
  induction m generalizing s with
  | zero =>
    rw [Nat.zero_add]
    cases hs : stop s.pc
    · simp [run, hs]
    · cases n <;> simp [run, hs]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [run]
    split
    · rfl
    · split
      · exact ih _
      · rfl
      · rfl

/-- A strict run that does not fault is a hardware run with the same result. -/
theorem run_strict_hw (cfg : Cfg) (rom : Mem) (stop : W → Bool) (fuel : Nat) (s : State)
    (h : ∀ e, run (step cfg rom) stop fuel s ≠ .fault e) :
    run (stepHW cfg rom) stop fuel s = run (step cfg rom) stop fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [run] at h ⊢
    split
    · rfl
    · rename_i hstop
      simp only [hstop] at h
      cases hs : step cfg rom s with
      | ok s' =>
        rw [hs] at h
        rw [step_hw hs (by simp)]
        exact ih s' h
      | swi n s' => rw [step_hw hs (by simp)]
      | fault e => rw [hs] at h; exact absurd rfl (h e)

/-! ## The decoder on a few literal halfwords -/

example : decode 0x1c04 = some (.addSub false 4 0 (.imm 0)) := by decide
example : decode 0x46f7 = some (.hiMov 15 14) := by decide
example : decode 0x4700 = some (.bx 0) := by decide
example : decode 0x4780 = none := by decide        -- blx r0 (ARMv5)
example : decode 0xbe00 = none := by decide        -- bkpt (ARMv5)
example : decode 0xe800 = none := by decide        -- blx suffix (ARMv5)
example : decode 0x4608 = none := by decide        -- mov r0, r1 (low/low)
example : decode 0xb510 = some (.push true 0x10) := by decide
example : decode 0xbc01 = some (.pop false 0x01) := by decide
example : decode 0xdf08 = some (.swi 8) := by decide

end SafariRom.Thumb
