import SafariRom.Proof.Routine

/-!
# Each ROM routine computes the C-level routine

For every call context allowed by `CallsValid` and every Safari state and
draw the encounter can reach, the routine run by `SafariRom.romRoutines`
returns what `Safari.specRoutines` says. Each proof instantiates
`routine_run` with the checked symbolic run (`SymCheck.lean`, by
`native_decide`) for the input's class, and a coverage lemma: the spec's
result depends on the draw only through that class.
-/

set_option linter.unusedSimpArgs false

namespace SafariRom.Sym

open Thumb Gba Safari

theorem checkFlee_ok : checkFlee () = true := by native_decide
theorem checkBait_ok : checkBait () = true := by native_decide
theorem checkRock_ok : checkRock () = true := by native_decide
theorem checkWatch_ok : checkWatch () = true := by native_decide
theorem checkThrow_ok : checkThrow () = true := by native_decide
theorem checkBall_ok : checkBall () = true := by native_decide

/-! ## Stopping at the return address -/

theorem not_allowed_ret {st : State} (h : RetOK st) : allowed (retAddr st) = false := by
  obtain ⟨-, hcode, hR, hG, -⟩ := h
  simp only [allowed, Bool.or_eq_false_iff, decide_eq_false_iff_not, List.any_eq_false]
  exact ⟨⟨hR, hG⟩, fun p hp => by simpa using hcode p hp⟩

theorem atRet_allowed {c : Call} (h : RetOK c.st) : ∀ pc, allowed pc = true → atRet c pc = false := by
  intro pc hpc
  simp only [atRet, decide_eq_false_iff_not]
  intro e; subst e; rw [not_allowed_ret h] at hpc; cases hpc

theorem atRet_ret (c : Call) : atRet c (retAddr c.st) = true := by simp [atRet]

theorem nil_stops (w : W) (h : ([] : List Nat).contains w.toNat = true) : False := by simp at h

/-! ## Draw classes -/

theorem any_sat_ofNat (n : Nat) : SymInfo.any.Sat (BitVec.ofNat 32 n) := any_sat _

theorem anyDraw_sat {r : Nat} (hr : r < 65536) (m k : Nat) (hk : r % m = k) :
    (anyDraw (some (m, k))).Sat (BitVec.ofNat 32 r) := by
  have : (BitVec.ofNat 32 r).toNat = r := toNat_ofNat_lt (by omega)
  refine ⟨Nat.zero_le _, ?_, Nat.mod_one _, fun m' k' h => ?_, by simp [anyDraw]⟩
  · simp only [anyDraw]; omega
  · simp only [anyDraw, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rw [this]; exact hk

theorem drawsSat_one {r : Nat} (hr : r < 65536) (m : Nat) :
    DrawsSat [anyDraw (some (m, r % m))] [r] := by
  intro j
  cases j with
  | zero => exact anyDraw_sat hr m _ rfl
  | succ j => simp only [List.getD_cons_succ, List.getD_nil]; exact any_sat _

theorem drawsSat_nil : DrawsSat [] [] := by
  intro j; simp only [List.getD_nil]; exact any_sat _

/-! ## Values of the symbols -/

section
variable {st : State} {s : SafariState} {M : Nat} {ds : List Nat}
@[simp] theorem rhoOf_sB : rhoOf st s M ds sB = BitVec.ofNat 32 s.balls := rfl
@[simp] theorem rhoOf_sFa : rhoOf st s M ds sFa = BitVec.ofNat 32 s.factor := rfl
@[simp] theorem rhoOf_sE : rhoOf st s M ds sE = BitVec.ofNat 32 s.escape := rfl
@[simp] theorem rhoOf_sBt : rhoOf st s M ds sBt = BitVec.ofNat 32 s.bait := rfl
@[simp] theorem rhoOf_sRk : rhoOf st s M ds sRk = BitVec.ofNat 32 s.rock := rfl
@[simp] theorem rhoOf_sM : rhoOf st s M ds sM = BitVec.ofNat 32 M := rfl
theorem rhoOf_sP : rhoOf st s M ds sP = BitVec.ofNat 32 (structPtr st.ram) := rfl
theorem rhoOf_sR : rhoOf st s M ds sR = retAddr st := rfl
end

theorem rhoOf_sP_bound {e : Nat} {st : State} (h : CallOK e st) (s : SafariState) (M : Nat)
    (ds : List Nat) : (rhoOf st s M ds sP).toNat + 0x7c < 2 ^ 32 := by
  obtain ⟨-, -, -, -, -, -, -, hp2, -⟩ := h
  have hp : structPtr st.ram + 0x100 ≤ heapEnd := hp2
  rw [heapEnd_val] at hp
  rw [rhoOf_sP, toNat_ofNat_lt (by omega)]; omega

theorem lin_exact (ρ : Nat → W) (i : Nat) : (AV.lin i 1 0).exact ρ = some (ρ i) := by
  simp [AV.exact]

theorem ofN_exact (ρ : Nat → W) (n : Nat) : (ofN n).exact ρ = some (BitVec.ofNat 32 n) := rfl

/-! ## Flee -/

theorem flee_cover (s : SafariState) (he : s.escape = 9) (r : Nat) :
    fleeCheck s r = fleeCheck ⟨0, 0, 9, s.bait, s.rock⟩ (r % 100) := by
  simp only [fleeCheck, fleeLevel, he, Nat.mod_mod]

theorem aiScript_extra {st : State} (h : w32 st.ram sym_sAIScriptPtr = sym_AI_Safari) (ρ : Nat → W) :
    ExtraOK ρ st.ram ⟨.abs sym_sAIScriptPtr, 4, .val (BitVec.ofNat 32 sym_AI_Safari)⟩ := by
  refine ⟨sym_sAIScriptPtr, rfl, by decide, by decide, Or.inr (by decide), ?_⟩
  simp only [AV.Holds, readN_four]
  rw [← h, w32]; simp

theorem rom_flee (cfg : Cfg) (rom : Mem) (hfp : FpMatches rom) {c : Call} (hc : FleeOK c.st)
    {s : SafariState} (hsm : Small s) (he : s.escape = 9) (hrk : s.rock < 7) (hbt : s.bait < 7)
    {r : Nat} (hr : r < 65536) :
    romFlee cfg rom c s r = some (fleeCheck s r) := by
  have hk := checkFlee_ok
  simp only [checkFlee, bytes7, List.all_eq_true, List.mem_range] at hk
  have hok := hk s.rock hrk s.bait hbt (r % 100) (Nat.mod_lt _ (by decide))
  simp only [fleeOK, fleeCall] at hok
  obtain ⟨B, g', hchk, hrun, hcB⟩ := routine_run cfg rom hfp (M := 1) hc.1 hsm
    ⟨Nat.le_refl _, by decide⟩ (Or.inl rfl) (Or.inl rfl) (Or.inr (by rw [he])) (Or.inr rfl)
    (Or.inr rfl) (drawsSat_one hr 100) (by simp; omega)
    (fun cl hcl => by simp only [List.mem_singleton] at hcl; subst hcl; exact aiScript_extra hc.2 _)
    (atRet_allowed hc.1.2.1) (atRet_ret c) (fun w h => (nil_stops w h).elim) hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨-, hcell⟩ := hchk
  have hw := w32_of_cell hcB hcell (ofN_exact _ _)
  unfold romFlee
  rw [hrun]
  simp only [hw]
  rw [flee_cover s he r]
  cases fleeCheck ⟨0, 0, 9, s.bait, s.rock⟩ (r % 100) <;> decide

/-! ## Bait and rock -/

theorem ite_lt {p : Prop} [Decidable p] {a b n : Nat} (ha : a < n) (hb : b < n) :
    (if p then a else b) < n := by
  by_cases hp : p
  · rw [if_pos hp]; exact ha
  · rw [if_neg hp]; exact hb

theorem throwBait_small (t : SafariState) (r : Nat) :
    (throwBait t r).factor < 256 ∧ (throwBait t r).bait < 256 ∧ (throwBait t r).rock < 256 := by
  simp only [throwBait, baitFactor, u8]
  exact ⟨ite_lt (by omega) (by omega), ite_lt (by omega) (by omega), by omega⟩

theorem throwRock_small (t : SafariState) (r : Nat) :
    (throwRock t r).factor < 256 ∧ (throwRock t r).bait < 256 ∧ (throwRock t r).rock < 256 := by
  simp only [throwRock, rockFactor, u8]
  exact ⟨ite_lt (by omega) (by omega), by omega, ite_lt (by omega) (by omega)⟩

theorem bait_cover (s : SafariState) (r : Nat) :
    throwBait s r = ⟨s.balls, (throwBait ⟨0, s.factor, 9, s.bait, 0⟩ (r % 5)).factor, s.escape,
      (throwBait ⟨0, s.factor, 9, s.bait, 0⟩ (r % 5)).bait,
      (throwBait ⟨0, s.factor, 9, s.bait, 0⟩ (r % 5)).rock⟩ := by
  simp [throwBait, Nat.mod_mod]

theorem rock_cover (s : SafariState) (r : Nat) :
    throwRock s r = ⟨s.balls, (throwRock ⟨0, s.factor, 9, 0, s.rock⟩ (r % 5)).factor, s.escape,
      (throwRock ⟨0, s.factor, 9, 0, s.rock⟩ (r % 5)).bait,
      (throwRock ⟨0, s.factor, 9, 0, s.rock⟩ (r % 5)).rock⟩ := by
  simp [throwRock, Nat.mod_mod]

theorem mk_toNat {b f e bt rk : Nat} (hb : b < 2 ^ 32) (hf : f < 2 ^ 32) (he : e < 2 ^ 32)
    (hbt : bt < 2 ^ 32) (hrk : rk < 2 ^ 32) :
    (⟨(BitVec.ofNat 32 b).toNat, (BitVec.ofNat 32 f).toNat, (BitVec.ofNat 32 e).toNat,
      (BitVec.ofNat 32 bt).toNat, (BitVec.ofNat 32 rk).toNat⟩ : SafariState) = ⟨b, f, e, bt, rk⟩ := by
  rw [toNat_ofNat_lt hb, toNat_ofNat_lt hf, toNat_ofNat_lt he, toNat_ofNat_lt hbt,
    toNat_ofNat_lt hrk]

theorem rom_bait (cfg : Cfg) (rom : Mem) (hfp : FpMatches rom) {c : Call}
    (hc : CallOK sym_HandleAction_ThrowBait c.st) {s : SafariState} (hsm : Small s)
    (hbt : s.bait < 7) (hF : s.factor ∈ factorSet) {r : Nat} (hr : r < 65536) :
    romState cfg rom c s [r] = some (throwBait s r) := by
  have hk := checkBait_ok
  simp only [checkBait, bytes7, List.all_eq_true, List.mem_range] at hk
  have hok := hk s.bait hbt s.factor hF (r % 5) (Nat.mod_lt _ (by decide))
  simp only [baitOK, baitCall] at hok
  obtain ⟨B, g', hchk, hrun, hcB⟩ := routine_run cfg rom hfp (M := 1) hc hsm
    ⟨Nat.le_refl _, by decide⟩ (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
    (drawsSat_one hr 5) (by simp; omega) (fun cl hcl => by simp at hcl)
    (atRet_allowed hc.2.1) (atRet_ret c) (fun w h => (nil_stops w h).elim) hok
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨-, hsaf⟩ := hchk
  have hd := safari_decode hcB hsaf (rhoOf_sP_bound hc _ _ _) (lin_exact _ _) (ofN_exact _ _)
    (lin_exact _ _) (ofN_exact _ _) (ofN_exact _ _)
  unfold romState; rw [hrun]; simp only [hd, rhoOf_sB, rhoOf_sE]
  obtain ⟨h1, h2, h3⟩ := throwBait_small ⟨0, s.factor, 9, s.bait, 0⟩ (r % 5)
  obtain ⟨sb, -, se, -, -⟩ := hsm
  rw [bait_cover s r, mk_toNat (by omega) (by omega) (by omega) (by omega) (by omega)]

theorem rom_rock (cfg : Cfg) (rom : Mem) (hfp : FpMatches rom) {c : Call}
    (hc : CallOK sym_HandleAction_ThrowRock c.st) {s : SafariState} (hsm : Small s)
    (hrk : s.rock < 7) (hF : s.factor ∈ factorSet) {r : Nat} (hr : r < 65536) :
    romState cfg rom c s [r] = some (throwRock s r) := by
  have hk := checkRock_ok
  simp only [checkRock, bytes7, List.all_eq_true, List.mem_range] at hk
  have hok := hk s.rock hrk s.factor hF (r % 5) (Nat.mod_lt _ (by decide))
  simp only [rockOK, rockCall] at hok
  obtain ⟨B, g', hchk, hrun, hcB⟩ := routine_run cfg rom hfp (M := 1) hc hsm
    ⟨Nat.le_refl _, by decide⟩ (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
    (drawsSat_one hr 5) (by simp; omega) (fun cl hcl => by simp at hcl)
    (atRet_allowed hc.2.1) (atRet_ret c) (fun w h => (nil_stops w h).elim) hok
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨-, hsaf⟩ := hchk
  have hd := safari_decode hcB hsaf (rhoOf_sP_bound hc _ _ _) (lin_exact _ _) (ofN_exact _ _)
    (lin_exact _ _) (ofN_exact _ _) (ofN_exact _ _)
  unfold romState; rw [hrun]; simp only [hd, rhoOf_sB, rhoOf_sE]
  obtain ⟨h1, h2, h3⟩ := throwRock_small ⟨0, s.factor, 9, 0, s.rock⟩ (r % 5)
  obtain ⟨sb, -, se, -, -⟩ := hsm
  rw [rock_cover s r, mk_toNat (by omega) (by omega) (by omega) (by omega) (by omega)]

/-! ## Watching -/

theorem watch_cover (s : SafariState) :
    watchesCarefully chansey s =
      (⟨s.balls, (watchesCarefully chansey ⟨0, s.factor, 9, s.bait, s.rock⟩).1.factor, s.escape,
        (watchesCarefully chansey ⟨0, s.factor, 9, s.bait, s.rock⟩).1.bait,
        (watchesCarefully chansey ⟨0, s.factor, 9, s.bait, s.rock⟩).1.rock⟩,
       (watchesCarefully chansey ⟨0, s.factor, 9, s.bait, s.rock⟩).2) := by
  obtain ⟨b, f, e, bt, rk⟩ := s
  unfold watchesCarefully
  by_cases h1 : rk = 0 <;> by_cases h2 : bt = 0 <;> by_cases h3 : rk - 1 = 0 <;>
    by_cases h4 : bt - 1 = 0 <;> simp [h1, h2, h3, h4]

theorem watch_small (t : SafariState) (ht : Small t) :
    (watchesCarefully chansey t).1.factor < 256 ∧ (watchesCarefully chansey t).1.bait < 256 ∧
      (watchesCarefully chansey t).1.rock < 256 := by
  obtain ⟨-, hf, -, hb, hr⟩ := ht
  unfold watchesCarefully
  by_cases h1 : t.rock = 0 <;> by_cases h2 : t.bait = 0 <;> by_cases h3 : t.rock - 1 = 0 <;>
    simp [h1, h2, h3, catchFactorInit, u8, chansey] <;> omega

theorem msgOf_code (m : Msg) : msgOf (msgCode m) = some m := by cases m <;> rfl

theorem rom_watch (cfg : Cfg) (rom : Mem) (hfp : FpMatches rom) {c : Call}
    (hc : CallOK sym_HandleAction_WatchesCarefully c.st) {s : SafariState} (hsm : Small s)
    (hrk : s.rock < 7) (hbt : s.bait < 7) (hF : s.factor ∈ factorSet) :
    romWatch cfg rom c s = some (watchesCarefully chansey s) := by
  have hk := checkWatch_ok
  simp only [checkWatch, bytes7, List.all_eq_true, List.mem_range] at hk
  have hok := hk s.rock hrk s.bait hbt s.factor hF
  simp only [watchOK, watchCall] at hok
  have hsm' : Small ⟨0, s.factor, 9, s.bait, s.rock⟩ := by
    obtain ⟨-, hf, -, hb, hr⟩ := hsm; exact ⟨by simp, hf, by simp, hb, hr⟩
  obtain ⟨h1, h2, h3⟩ := watch_small _ hsm'
  generalize hw : watchesCarefully chansey ⟨0, s.factor, 9, s.bait, s.rock⟩ = p at hok h1 h2 h3
  obtain ⟨s', m⟩ := p
  simp only at h1 h2 h3
  obtain ⟨B, g', hchk, hrun, hcB⟩ := routine_run cfg rom hfp (M := 1) (ds := []) hc hsm
    ⟨Nat.le_refl _, by decide⟩ (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
    drawsSat_nil (by simp) (fun cl hcl => by simp at hcl)
    (atRet_allowed hc.2.1) (atRet_ret c) (fun w h => (nil_stops w h).elim) hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨-, hsaf⟩, hmsg⟩ := hchk
  have hd := safari_decode hcB hsaf (rhoOf_sP_bound hc _ _ _) (lin_exact _ _) (ofN_exact _ _)
    (lin_exact _ _) (ofN_exact _ _) (ofN_exact _ _)
  have hm := b8_of_cell hcB rfl hmsg (ofN_exact _ _)
  unfold romWatch; rw [hrun]
  simp only [hd, hm, rhoOf_sB, rhoOf_sE]
  obtain ⟨sb, -, se, -, -⟩ := hsm
  rw [toNat_ofNat_lt (show msgCode m < 2 ^ 32 by cases m <;> decide), msgOf_code, watch_cover s, hw,
    mk_toNat (by omega) (by omega) (by omega) (by omega) (by omega)]
  rfl

/-! ## Throwing a ball -/

theorem rom_throw (cfg : Cfg) (rom : Mem) (hfp : FpMatches rom) {c : Call}
    (hc : CallOK sym_HandleAction_SafariZoneBallThrow c.st) {s : SafariState} (hsm : Small s)
    (hb1 : 1 ≤ s.balls) (hb30 : s.balls ≤ 30) :
    romState cfg rom c s [] = some { s with balls := s.balls - 1 } := by
  have hk := checkThrow_ok
  simp only [checkThrow, List.all_eq_true, List.mem_range] at hk
  have hok := hk (s.balls - 1) (by omega)
  rw [show s.balls - 1 + 1 = s.balls by omega] at hok
  simp only [throwOK, throwCall] at hok
  obtain ⟨B, g', hchk, hrun, hcB⟩ := routine_run cfg rom hfp (M := 1) (ds := []) hc hsm
    ⟨Nat.le_refl _, by decide⟩ (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    drawsSat_nil (by simp) (fun cl hcl => by simp at hcl)
    (atRet_allowed hc.2.1) (atRet_ret c) (fun w h => (nil_stops w h).elim) hok
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨-, hsaf⟩ := hchk
  have hd := safari_decode hcB hsaf (rhoOf_sP_bound hc _ _ _) (ofN_exact _ _) (lin_exact _ _)
    (lin_exact _ _) (lin_exact _ _) (lin_exact _ _)
  unfold romState; rw [hrun]; simp only [hd, rhoOf_sFa, rhoOf_sE, rhoOf_sBt, rhoOf_sRk]
  obtain ⟨sb, sf, se, sbt, srk⟩ := hsm
  rw [mk_toNat (by omega) (by omega) (by omega) (by omega) (by omega)]

/-! ## The ball -/

theorem ball_cover (F M : Nat) (hM : 1 ≤ M) : ballOdds F M = ballOdds F 1 := by
  simp only [ballOdds]
  rw [show M * 3 - M * 2 = M by omega, Nat.mul_div_mul_right _ _ (by omega)]
  simp

theorem shakeClasses_getD (t j i : Nat) :
    (shakeClasses t j).getD i SymInfo.any =
      if i < 4 then
        (if i < j then { lo := 0, hi := t - 1 } else if i = j then { lo := t, hi := 65535 }
          else anyDraw none)
      else SymInfo.any := by
  simp only [shakeClasses, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range]
  by_cases h : i < 4 <;> simp [h]

theorem lt_sat {t r : Nat} (hr : r < 65536) (h : r < t) :
    ({ lo := 0, hi := t - 1 } : SymInfo).Sat (BitVec.ofNat 32 r) := by
  refine ⟨Nat.zero_le _, ?_, Nat.mod_one _, fun m k h => by simp at h, by simp⟩
  show (BitVec.ofNat 32 r).toNat ≤ t - 1
  rw [toNat_ofNat_lt (by omega)]; omega

theorem ge_sat {t r : Nat} (hr : r < 65536) (h : t ≤ r) :
    ({ lo := t, hi := 65535 } : SymInfo).Sat (BitVec.ofNat 32 r) := by
  refine ⟨?_, ?_, Nat.mod_one _, fun m k h => by simp at h, by simp⟩
  · show t ≤ (BitVec.ofNat 32 r).toNat
    rw [toNat_ofNat_lt (by omega)]; omega
  · show (BitVec.ofNat 32 r).toNat ≤ 65535
    rw [toNat_ofNat_lt (by omega)]; omega

theorem none_sat {r : Nat} (hr : r < 65536) : (anyDraw none).Sat (BitVec.ofNat 32 r) := by
  refine ⟨Nat.zero_le _, ?_, Nat.mod_one _, fun m k h => by simp [anyDraw] at h, by simp [anyDraw]⟩
  simp only [anyDraw]; rw [toNat_ofNat_lt (by omega)]; omega

theorem getD4 {r1 r2 r3 r4 i : Nat} (hi : i < 4) :
    [r1, r2, r3, r4].getD i 0 = if i = 0 then r1 else if i = 1 then r2 else if i = 2 then r3 else r4 := by
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

theorem shake_lt {t r1 r2 r3 r4 i : Nat} (hi : i < 4) (h : i < shakeCount t r1 r2 r3 r4) :
    [r1, r2, r3, r4].getD i 0 < t := by
  unfold shakeCount at h
  rw [getD4 hi]
  by_cases a1 : r1 < t <;> by_cases a2 : r2 < t <;> by_cases a3 : r3 < t <;>
    by_cases a4 : r4 < t <;> simp only [a1, a2, a3, a4, ↓reduceIte] at h <;>
    by_cases e0 : i = 0 <;> by_cases e1 : i = 1 <;> by_cases e2 : i = 2 <;>
    simp only [e0, e1, e2, ↓reduceIte, Nat.reduceEqDiff] <;> omega

theorem shake_ge {t r1 r2 r3 r4 i : Nat} (hi : i < 4) (h : i = shakeCount t r1 r2 r3 r4) :
    t ≤ [r1, r2, r3, r4].getD i 0 := by
  unfold shakeCount at h
  rw [getD4 hi]
  by_cases a1 : r1 < t <;> by_cases a2 : r2 < t <;> by_cases a3 : r3 < t <;>
    by_cases a4 : r4 < t <;> simp only [a1, a2, a3, a4, ↓reduceIte] at h <;>
    by_cases e0 : i = 0 <;> by_cases e1 : i = 1 <;> by_cases e2 : i = 2 <;>
    simp only [e0, e1, e2, ↓reduceIte, Nat.reduceEqDiff] <;> omega

/-- The draws of a ball throw are in the classes of their shake path. -/
theorem drawsSat_shake {t r1 r2 r3 r4 : Nat} (h1 : r1 < 65536) (h2 : r2 < 65536)
    (h3 : r3 < 65536) (h4 : r4 < 65536) :
    DrawsSat (shakeClasses t (shakeCount t r1 r2 r3 r4)) [r1, r2, r3, r4] := by
  intro i
  rw [shakeClasses_getD]
  by_cases hi : i < 4
  rotate_left
  · simp only [hi, ↓reduceIte]; exact any_sat _
  simp only [hi, ↓reduceIte]
  have hr : [r1, r2, r3, r4].getD i 0 < 65536 := by
    match i, hi with
    | 0, _ => exact h1
    | 1, _ => exact h2
    | 2, _ => exact h3
    | 3, _ => exact h4
  by_cases a : i < shakeCount t r1 r2 r3 r4
  · rw [if_pos a]; exact lt_sat hr (shake_lt hi a)
  by_cases b : i = shakeCount t r1 r2 r3 r4
  · rw [if_neg a, if_pos b]; exact ge_sat hr (shake_ge hi b)
  · rw [if_neg a, if_neg b]; exact none_sat hr

theorem rd16_setWidth {m : Mem} {a : Nat} {v : Nat} (h : w16 m a = v) (hv : v < 2 ^ 32) :
    readN m (BitVec.ofNat 32 a) 2 = BitVec.ofNat 32 v := by
  apply BitVec.eq_of_toNat_eq
  show ((rd16 m (BitVec.ofNat 32 a)).setWidth 32).toNat = _
  rw [BitVec.toNat_setWidth, toNat_ofNat_lt hv, ← h, w16]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide))

theorem rd32_val {m : Mem} {a : Nat} {v : Nat} (h : w32 m a = v) (hv : v < 2 ^ 32) :
    readN m (BitVec.ofNat 32 a) 4 = BitVec.ofNat 32 v := by
  apply BitVec.eq_of_toNat_eq
  rw [readN_four, toNat_ofNat_lt hv, ← h, w32]

theorem rd8_val {m : Mem} {a : Nat} {v : Nat} (h : b8 m a = v) (hv : v < 2 ^ 32) :
    readN m (BitVec.ofNat 32 a) 1 = BitVec.ofNat 32 v := by
  apply BitVec.eq_of_toNat_eq
  rw [readN_one, toNat_setWidth8, toNat_ofNat_lt hv, ← h, b8]

theorem ball_extra {M : Nat} {st : State} (hc : BallOK M st) (hM : M < 65536) (s : SafariState)
    (ds : List Nat) : ∀ cl ∈ ballCells, ExtraOK (rhoOf st s M ds) st.ram cl := by
  obtain ⟨-, hx, hi, ha, hh, hm, hs⟩ := hc
  intro cl hcl
  simp only [ballCells, List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, rfl, by decide, by decide, Or.inl (by decide), rd32_val hx (by decide)⟩
  · exact ⟨_, rfl, by decide, by decide, Or.inl (by decide), rd16_setWidth hi (by decide)⟩
  · exact ⟨_, rfl, by decide, by decide, Or.inl (by decide), rd8_val ha (by decide)⟩
  · refine ⟨_, rfl, by decide, by decide, Or.inl (by decide), ?_⟩
    show _ = 1 * BitVec.ofNat 32 M + 0
    rw [rd16_setWidth hh (by omega)]; simp
  · refine ⟨_, rfl, by decide, by decide, Or.inl (by decide), ?_⟩
    show _ = 1 * BitVec.ofNat 32 M + 0
    rw [rd16_setWidth hm (by omega)]; simp
  · exact ⟨_, rfl, by decide, by decide, Or.inl (by decide), rd32_val hs (by decide)⟩

theorem setMon_not_allowed : allowed (BitVec.ofNat 32 sym_SetMonData) = false := by decide

theorem rom_ball (cfg : Cfg) (rom : Mem) (hfp : FpMatches rom) {c : Call} {M : Nat}
    (hc : BallOK M c.st) (hM : 1 ≤ M ∧ M ≤ 65535) {s : SafariState} (hsm : Small s)
    (hF : s.factor ∈ factorSet) {r1 r2 r3 r4 : Nat} (h1 : r1 < 65536) (h2 : r2 < 65536)
    (h3 : r3 < 65536) (h4 : r4 < 65536) :
    romBall cfg rom c s r1 r2 r3 r4 = specBall M s r1 r2 r3 r4 := by
  have hk := checkBall_ok
  simp only [checkBall, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨hodds, hroot⟩, hpos⟩, hj⟩ := hk s.factor hF
  have hjle := shakeCount_le (thrOf s.factor) r1 r2 r3 r4
  have hok := hj (shakeCount (thrOf s.factor) r1 r2 r3 r4) (by omega)
  simp only [ballOK, ballCall] at hok
  have hret := hc.1.2.1
  obtain ⟨B, g', hchk, hrun, hcB⟩ := routine_run cfg rom hfp (M := M) (ds := [r1, r2, r3, r4])
    (stop := fun pc => atRet c pc || decide (pc = BitVec.ofNat 32 sym_SetMonData)) hc.1 hsm hM
    (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    (drawsSat_shake h1 h2 h3 h4) (by simp; omega) (ball_extra hc (by omega) s _)
    (fun pc hpc => by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      refine ⟨atRet_allowed hret pc hpc, fun e => ?_⟩
      rw [e, setMon_not_allowed] at hpc; cases hpc)
    (by simp [atRet_ret])
    (fun w hw => by
      simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hw
      have : w = BitVec.ofNat 32 sym_SetMonData := by
        apply BitVec.eq_of_toNat_eq; rw [hw, toNat_ofNat_lt (by decide)]
      simp [this])
    hok
  have hspec : specBall M s r1 r2 r3 r4 =
      if h : shakeCount (thrOf s.factor) r1 r2 r3 r4 < 4 then some (.shakes ⟨_, h⟩)
      else some .caught := by
    simp only [specBall, ball_cover s.factor M hM.1, thrOf]
    rw [if_neg (by omega), if_neg (by omega)]
    rfl
  rw [hspec]
  have hpc := hcB.pc
  simp only [romBall, hrun]
  by_cases hj4 : shakeCount (thrOf s.factor) r1 r2 r3 r4 < 4
  · simp only [hj4, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, atRetA] at hchk
    obtain ⟨⟨hpcB, hscr⟩, hk⟩ := hchk
    rw [hpcB] at hpc
    have hpc' : g'.cpu.pc = retAddr c.st := by
      have := hpc; simp only [AV.Holds, rhoOf_sR] at this
      show g'.cpu.r 15 = _; rw [this]; simp
    have hne : ¬ g'.cpu.pc = BitVec.ofNat 32 sym_SetMonData := by
      rw [hpc']
      intro e; apply hret.2.2.2.2; rw [e, toNat_ofNat_lt (by decide)]
    have hs := w32_of_cell hcB hscr (ofN_exact _ _)
    have hk' := b8_of_cell hcB rfl hk (ofN_exact _ _)
    rw [toNat_ofNat_lt (by decide)] at hs
    rw [toNat_ofNat_lt (by omega)] at hk'
    rw [if_neg hne, dif_pos ⟨hs, by rw [hk']; exact hj4⟩, dif_pos hj4]
    simp only [hk']
  · simp only [hj4, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hpcB, hscr⟩ := hchk
    rw [hpcB] at hpc; simp only [ofN, AV.Holds] at hpc
    have hs := w32_of_cell hcB hscr (ofN_exact _ _)
    rw [toNat_ofNat_lt (by decide)] at hs
    have hpc' : g'.cpu.pc = BitVec.ofNat 32 sym_SetMonData := hpc
    simp only [hpc', hs, ↓reduceIte, hj4, dite_false]

end SafariRom.Sym
