import SafariRom.Proof.Step

/-!
# Concrete values behind the symbolic rules
-/

set_option linter.unusedSimpArgs false

namespace SafariRom.Sym

open Thumb Gba

theorem shiftC_lsl_fst (x : W) (n : Nat) (c : Bool) : (shiftC .lsl x n c).1 = x <<< n := by
  unfold shiftC
  split
  · subst_vars; simp
  · simp only
    split
    · rfl
    · split
      · subst_vars; simp
      · simp only; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
        rw [Nat.shiftLeft_eq]
        have : 2 ^ 32 ∣ 2 ^ n := Nat.pow_dvd_pow 2 (by omega)
        rw [Nat.mul_mod, Nat.mod_eq_zero_of_dvd this]; simp

theorem shiftC_lsr_fst (x : W) (n : Nat) (c : Bool) (h0 : n ≠ 0) (h32 : n < 32) :
    (shiftC .lsr x n c).1 = x >>> n := by
  simp [shiftC, h0, h32]

theorem immAmount_lsl (n : Nat) : immAmount .lsl n = n := by simp [immAmount]
theorem immAmount_lsr (n : Nat) (h : n ≠ 0) : immAmount .lsr n = n := by simp [immAmount, h]

theorem awc_add (x y : W) : (awc x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq; simp [awc, BitVec.toNat_add]

theorem awc_sub (x y : W) : (awc x (~~~y) true).1 = x - y := by
  apply BitVec.eq_of_toNat_eq
  simp only [awc, BitVec.toNat_ofNat, BitVec.toNat_not, BitVec.toNat_sub, Bool.toNat_true]
  have := y.isLt; omega

theorem range_sound {cx : ExCtx} {ρ : Nat → W} (hs : Sat cx ρ) {x : AV} {lo hi : Nat} {a : W}
    (hr : x.range cx = some (lo, hi)) (hx : x.Holds ρ a) : lo ≤ a.toNat ∧ a.toNat ≤ hi := by
  cases x with
  | val w => simp only [AV.range, Option.some.injEq, Prod.mk.injEq] at hr; simp only [AV.Holds] at hx; subst hx; omega
  | rng l n =>
    simp only [AV.range] at hr; split at hr
    · simp only [Option.some.injEq, Prod.mk.injEq] at hr; simp only [AV.Holds] at hx; omega
    · simp at hr
  | lin i k off =>
    simp only [AV.range] at hr; split at hr
    · rename_i h
      obtain ⟨rfl, hlt⟩ := h
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      simp only [AV.Holds] at hx; subst hx
      have h1 := (hs i).1; have h2 := (hs i).2.1
      have : (1 * ρ i + off).toNat = (ρ i).toNat + off.toNat := by
        have e : (1 : W) * ρ i = ρ i := by simp
        rw [e, BitVec.toNat_add, Nat.mod_eq_of_lt (by simp [two32] at hlt; omega)]
      rw [this]; omega
    · simp at hr
  | top => simp [AV.range] at hr

/-- The flags `cmpFlags` claims agree with `cmp`'s. -/
theorem cmpFlags_sound {cx : ExCtx} {ρ : Nat → W} (hs : Sat cx ρ) {x y : AV} {a b : W}
    (hx : x.Holds ρ a) (hy : y.Holds ρ b) :
    (∀ t, (cmpFlags cx x y).1 = some t → (awc a (~~~b) true).1.msb = t) ∧
    (∀ t, (cmpFlags cx x y).2.1 = some t → ((awc a (~~~b) true).1 == 0) = t) ∧
    (∀ t, (cmpFlags cx x y).2.2.1 = some t → (awc a (~~~b) true).2.1 = t) ∧
    (∀ t, (cmpFlags cx x y).2.2.2 = some t → (awc a (~~~b) true).2.2 = t) := by
  unfold cmpFlags
  split
  · rename_i xl xh yl yh hrx hry
    obtain ⟨ha1, ha2⟩ := range_sound hs hrx hx
    obtain ⟨hb1, hb2⟩ := range_sound hs hry hy
    have hbn : (~~~b).toNat = 2 ^ 32 - 1 - b.toNat := by simp [BitVec.toNat_not]
    have hab := a.isLt; have hbb := b.isLt
    -- the carry: a ≥ b
    have hC : (awc a (~~~b) true).2.1 = decide (b.toNat ≤ a.toNat) := by
      simp only [awc, hbn, Bool.toNat_true]; congr 1; apply propext; omega
    have hres : (awc a (~~~b) true).1.toNat = (a.toNat + 2 ^ 32 - b.toNat) % 2 ^ 32 := by
      simp only [awc, BitVec.toNat_ofNat, hbn, Bool.toNat_true]; congr 1; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      simp only at ht
      split at ht
      · rename_i hsmall
        rw [BitVec.msb_eq_decide, hres]
        split at ht
        · simp at ht; subst ht; simp; omega
        · split at ht
          · simp at ht; subst ht; simp; omega
          · simp at ht
      · simp at ht
    · intro t ht
      simp only at ht
      have hz : ((awc a (~~~b) true).1 == 0) = decide (a.toNat = b.toNat) := by
        rw [show ((awc a (~~~b) true).1 == 0) = decide ((awc a (~~~b) true).1.toNat = 0) by
          apply Bool.eq_iff_iff.mpr
          rw [beq_iff_eq, decide_eq_true_iff]
          constructor
          · intro e; rw [e]; rfl
          · intro e; exact BitVec.eq_of_toNat_eq (by rw [e]; rfl)]
        rw [hres]; congr 1; apply propext; omega
      rw [hz]
      split at ht
      · simp at ht; subst ht; simp; omega
      · split at ht
        · simp at ht; subst ht; simp; omega
        · simp at ht
    · intro t ht
      simp only at ht
      rw [hC]
      split at ht
      · simp at ht; subst ht; simp; omega
      · split at ht
        · simp at ht; subst ht; simp; omega
        · simp at ht
    · intro t ht
      simp only at ht
      split at ht
      · rename_i hsmall
        simp only [Option.some.injEq] at ht; subst ht
        simp only [awc, decide_eq_false_iff_not, Decidable.not_not, Bool.toNat_true]
        rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
        simp only [BitVec.toNat_ofNat, hbn]
        split <;> split <;> split <;> omega
      · simp at ht
  · simp

theorem even_add_one_and (x : W) (h : x.toNat % 2 = 0) : (1 * x + 1) &&& ~~~1 = x := by
  have h' : x &&& 1 = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and]
    rw [show (1 : W).toNat = 1 from rfl, Nat.and_one_is_mod]; simpa using h
  bv_decide

theorem even_add_one_lsb (x : W) (h : x.toNat % 2 = 0) : (1 * x + 1).getLsbD 0 = true := by
  have h' : x &&& 1 = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and]
    rw [show (1 : W).toNat = 1 from rfl, Nat.and_one_is_mod]; simpa using h
  bv_decide

theorem and_zero_of_mask (m r z : W) (h1 : m &&& ~~~z = 0) (h2 : r &&& z = 0) :
    m &&& r = 0 ∧ r &&& m = 0 := by
  constructor <;> bv_decide

end SafariRom.Sym
