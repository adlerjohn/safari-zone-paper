import SafariRom.Proof.Routines
import SafariCompute.Context

/-!
# The ROM turn agrees with the C-level turn on reachable states

`romTurn_agree`: for every valid environment, every history, and every
hidden state `emb c v` with `c` in scope, the turn built from the ROM
routines equals the turn built from `specRoutines`. This is the hypothesis of
`Safari.main_rom_of_agree`.
-/

set_option linter.unusedSimpArgs false

namespace SafariRom.Sym

open Thumb Gba Safari

theorem factorSet_bait' : ∀ F ∈ factorSet, baitFactor F ∈ factorSet := by decide
theorem factorSet_rock' : ∀ F ∈ factorSet, rockFactor F ∈ factorSet := by decide
theorem factorSet_lt : ∀ F ∈ factorSet, F < 256 := by decide
theorem chanseyE_val : chanseyE = 9 := by decide

/-- The facts the routine theorems need about an in-scope hidden state. -/
theorem emb_facts {c : Ctx} (hc : inScope 30 c = true) (v : Fin 6) :
    (emb c v).balls ≤ 30 ∧ (emb c v).factor ∈ factorSet ∧ (emb c v).escape = 9 ∧
      (emb c v).bait ≤ 5 ∧ (emb c v).rock ≤ 5 := by
  simp only [inScope, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hc
  have hv := v.isLt
  unfold emb
  cases c.k with
  | bt => exact ⟨hc.1, hc.2, chanseyE_val, by simp; omega, by simp⟩
  | rk => refine ⟨hc.1, hc.2, chanseyE_val, by simp, ?_⟩; simp only; omega

theorem small_of {s : SafariState} (hb : s.balls ≤ 30) (hF : s.factor ∈ factorSet)
    (he : s.escape = 9) (hbt : s.bait < 7) (hrk : s.rock < 7) : Small s :=
  ⟨by omega, factorSet_lt _ hF, by omega, by omega, by omega⟩

theorem throwBait_facts (s : SafariState) (r : Nat) (hF : s.factor ∈ factorSet) :
    (throwBait s r).balls = s.balls ∧ (throwBait s r).factor ∈ factorSet ∧
      (throwBait s r).escape = s.escape ∧ (throwBait s r).bait < 7 ∧ (throwBait s r).rock < 7 := by
  refine ⟨rfl, factorSet_bait' _ hF, rfl, ?_, by simp [throwBait]⟩
  simp only [throwBait]
  by_cases h : u8 (s.bait + (r % 5 + 2)) > 6
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega

theorem throwRock_facts (s : SafariState) (r : Nat) (hF : s.factor ∈ factorSet) :
    (throwRock s r).balls = s.balls ∧ (throwRock s r).factor ∈ factorSet ∧
      (throwRock s r).escape = s.escape ∧ (throwRock s r).bait < 7 ∧ (throwRock s r).rock < 7 := by
  refine ⟨rfl, factorSet_rock' _ hF, rfl, by simp [throwRock], ?_⟩
  simp only [throwRock]
  by_cases h : u8 (s.rock + (r % 5 + 2)) > 6
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega

theorem romTurn_agree (cfg : Cfg) (rom : Mem) (hfp : FpMatches rom) (e : Env) (he : e.Valid)
    (hist : List (Act × Draws)) (c : Ctx) (v : Fin 6) (hc : inScope 30 c = true) (a : Act)
    (d : Draws) :
    turnOf (romRoutines cfg rom (e.calls hist)) (emb c v) a d =
      turnOf (specRoutines e.maxHP) (emb c v) a d := by
  obtain ⟨hM1, hM2, hV⟩ := he
  obtain ⟨hflee, hbaitC, hrockC, hwatchC, hthrowC, hballC⟩ := hV hist
  obtain ⟨hb, hF, hE, hbt, hrk⟩ := emb_facts hc v
  generalize emb c v = s at hb hF hE hbt hrk ⊢
  have sm : Small s := small_of hb hF hE (by omega) (by omega)
  -- each routine, on the states and draws a turn passes it
  have fl : ∀ r : Fin 65536, romFlee cfg rom (e.calls hist).flee s r.val = some (fleeCheck s r.val) :=
    fun r => rom_flee cfg rom hfp hflee sm hE (by omega) (by omega) r.isLt
  have watchOK : ∀ t : SafariState, t.balls ≤ 30 → t.factor ∈ factorSet → t.escape = 9 →
      t.bait < 7 → t.rock < 7 →
      romWatch cfg rom (e.calls hist).watch t = some (watchesCarefully chansey t) :=
    fun t h1 h2 h3 h4 h5 => rom_watch cfg rom hfp hwatchC (small_of h1 h2 h3 h4 h5) h5 h4 h2
  cases a with
  | run => rfl
  | bait =>
    obtain ⟨b1, b2, b3, b4, b5⟩ := throwBait_facts s d.2.1.val hF
    have bt := rom_bait cfg rom hfp hbaitC sm (by omega) hF d.2.1.isLt
    have w := watchOK (throwBait s d.2.1.val) (by omega) b2 (by omega) b4 b5
    simp only [turnOf, throwTurn, romRoutines, specRoutines, fl, bt, w]
  | rock =>
    obtain ⟨b1, b2, b3, b4, b5⟩ := throwRock_facts s d.2.1.val hF
    have rk := rom_rock cfg rom hfp hrockC sm (by omega) hF d.2.1.isLt
    have w := watchOK (throwRock s d.2.1.val) (by omega) b2 (by omega) b4 b5
    simp only [turnOf, throwTurn, romRoutines, specRoutines, fl, rk, w]
  | ball =>
    simp only [turnOf, ballTurnOf]
    by_cases h0 : s.balls = 0
    · simp only [h0, ↓reduceIte]
    simp only [h0, ↓reduceIte]
    have th := rom_throw cfg rom hfp hthrowC sm (by omega) hb
    have ba := rom_ball cfg rom hfp hballC ⟨hM1, by omega⟩ sm hF d.2.1.isLt d.2.2.1.isLt
      d.2.2.2.1.isLt d.2.2.2.2.isLt
    have w := watchOK { s with balls := s.balls - 1 } (by simp; omega) hF hE (by simp; omega)
      (by simp; omega)
    simp only [romRoutines, specRoutines, th, ba, fl]
    cases specBall e.maxHP s d.2.1.val d.2.2.1.val d.2.2.2.1.val d.2.2.2.2.val with
    | none => rfl
    | some res => cases res <;> simp only [w]

end SafariRom.Sym
