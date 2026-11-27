import SafariRom.Proof.Conc
import Std.Tactic.BVDecide

/-!
# Memory facts: reads after writes, addresses of abstract locations
-/

set_option linter.unusedSimpArgs false

namespace SafariRom.Sym

open Thumb Gba

/-! ## Bytes -/

/-- The store `storeV` performs for an aligned access of `n` bytes. -/
def wrN (m : Mem) (a v : W) : Nat → Mem
  | 1 => wr8 m a v
  | 2 => wr16 m a v
  | _ => wr32 m a v

theorem upd_ne {m : Mem} {a b : W} {x : BitVec 8} (h : b ≠ a) : upd m a x b = m b := by
  simp [upd, h]

theorem upd_eq {m : Mem} {a : W} {x : BitVec 8} : upd m a x a = x := by simp [upd]

theorem rd32_def (m : Mem) (a : W) : rd32 m a = m (a + 3) ++ m (a + 2) ++ m (a + 1) ++ m a := rfl
theorem rd16_def (m : Mem) (a : W) : rd16 m a = m (a + 1) ++ m a := rfl

theorem readN_wr_same (m : Mem) (a v : W) (n : Nat) (hn : sizeOK n) :
    readN (wrN m a v n) a n = if n = 4 then v else v &&& BitVec.ofNat 32 (2 ^ (8 * n) - 1) := by
  have h01 : a + 1 ≠ a := by bv_omega
  have h02 : a + 2 ≠ a := by bv_omega
  have h03 : a + 3 ≠ a := by bv_omega
  have h12 : a + 2 ≠ a + 1 := by bv_omega
  have h13 : a + 3 ≠ a + 1 := by bv_omega
  have h23 : a + 3 ≠ a + 2 := by bv_omega
  rcases hn with rfl | rfl | rfl
  · simp only [readN, wrN, wr8, upd_eq]; bv_decide
  · simp [readN, wrN, wr16, rd16_def, upd, h01]; bv_decide
  · simp [readN, wrN, wr32, rd32_def, upd, h01, h02, h03, h12, h13, h23]; bv_decide

/-! ## Addresses as numbers -/

theorem toNat_add_of_lt {x y : W} (h : x.toNat + y.toNat < 2 ^ 32) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

theorem toNat_add_ofNat {x : W} {i : Nat} (h : x.toNat + i < 2 ^ 32) :
    (x + BitVec.ofNat 32 i).toNat = x.toNat + i := by
  have : (BitVec.ofNat 32 i).toNat = i := by simp; omega
  rw [toNat_add_of_lt (by omega), this]

/-- Two byte addresses with different numbers differ. -/
theorem ne_of_toNat_ne {x y : W} (h : x.toNat ≠ y.toNat) : x ≠ y := fun e => h (e ▸ rfl)

/-- A write changes only the bytes `a … a+n-1`. -/
theorem wrN_other (m : Mem) (a v b : W) (n : Nat) (hn : sizeOK n)
    (ha : a.toNat + n ≤ 2 ^ 32) (hb : b.toNat < a.toNat ∨ a.toNat + n ≤ b.toNat) :
    wrN m a v n b = m b := by
  have hne : ∀ j < n, b ≠ a + BitVec.ofNat 32 j := by
    intro j hj; apply ne_of_toNat_ne
    rw [toNat_add_ofNat (by omega)]; omega
  have e1 := hne 1; have e2 := hne 2; have e3 := hne 3; have e0 := hne 0
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at e0
  rcases hn with rfl | rfl | rfl
  · simp [wrN, wr8, upd_ne (e0 (by omega))]
  · simp [wrN, wr16, upd_ne (e0 (by omega)), upd_ne (e1 (by omega))]
  · simp [wrN, wr32, upd_ne (e0 (by omega)), upd_ne (e1 (by omega)), upd_ne (e2 (by omega)),
      upd_ne (e3 (by omega))]

/-- A read depends only on the bytes `b … b+m-1`. -/
theorem readN_congr {m m' : Mem} (b : W) (k : Nat) (hk : sizeOK k)
    (h : ∀ j < k, m (b + BitVec.ofNat 32 j) = m' (b + BitVec.ofNat 32 j)) :
    readN m b k = readN m' b k := by
  have h0 := h 0; simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
  rcases hk with rfl | rfl | rfl
  · simp [readN, h0 (by omega)]
  · simp [readN, rd16_def, h0 (by omega), h 1 (by omega)]
  · simp only [readN, rd32_def, h0 (by omega)]
    rw [show (3 : W) = BitVec.ofNat 32 3 from rfl, show (2 : W) = BitVec.ofNat 32 2 from rfl,
      show (1 : W) = BitVec.ofNat 32 1 from rfl, h 1 (by omega), h 2 (by omega), h 3 (by omega)]

/-- A read of `k` bytes at `b` after a disjoint write of `n` bytes at `a`. -/
theorem readN_wr_disj (m : Mem) (a v b : W) (n k : Nat) (hn : sizeOK n) (hk : sizeOK k)
    (ha : a.toNat + n ≤ 2 ^ 32) (hb : b.toNat + k ≤ 2 ^ 32)
    (hd : b.toNat + k ≤ a.toNat ∨ a.toNat + n ≤ b.toNat) :
    readN (wrN m a v n) b k = readN m b k := by
  apply readN_congr b k hk
  intro j hj
  apply wrN_other m a v _ n hn ha
  rw [toNat_add_ofNat (by rcases hk with rfl | rfl | rfl <;> omega)]
  omega

end SafariRom.Sym

namespace SafariRom.Sym

open Thumb Gba

/-! ## Abstract addresses -/

section
variable {cx : ExCtx} {ρ : Nat → W}

theorem toNat_ofInt_add (x : W) (off : Int) (h0 : 0 ≤ (x.toNat : Int) + off)
    (h1 : (x.toNat : Int) + off < 2 ^ 32) :
    ((x + BitVec.ofInt 32 off).toNat : Int) = x.toNat + off := by
  rw [BitVec.toNat_add, BitVec.toNat_ofInt]
  have hx := x.isLt
  omega

/-- The concrete address of an abstract one, as an integer. -/
def Addr.num (ρ : Nat → W) : Addr → Int
  | .abs a => a
  | .base i off => (ρ i).toNat + off

theorem span_bounds (hs : Sat cx ρ) (a : Addr) (n : Nat) :
    (a.span cx n).1 ≤ a.num ρ ∧ a.num ρ + n ≤ (a.span cx n).2 := by
  cases a with
  | abs x => simp [Addr.span, Addr.num]
  | base i off =>
    have := (hs i).1; have := (hs i).2.1
    simp only [Addr.span, Addr.num]; omega

/-- An access whose span lies inside `[lo, hi) ⊆ [0, 2³²)` is at the address
`num`. -/
theorem at_toNat (hs : Sat cx ρ) (a : Addr) (n : Nat) (hn : 0 < n) (lo hi : Int) (h0 : 0 ≤ lo)
    (h1 : hi ≤ 2 ^ 32) (hlo : lo ≤ (a.span cx n).1) (hhi : (a.span cx n).2 ≤ hi) :
    ((a.at ρ).toNat : Int) = a.num ρ := by
  cases a with
  | abs x =>
    simp only [Addr.at, Addr.num, Addr.span] at hlo hhi ⊢
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  | base i off =>
    have := (hs i).1; have := (hs i).2.1
    simp only [Addr.at, Addr.num, Addr.span] at hlo hhi ⊢
    exact toNat_ofInt_add _ _ (by omega) (by omega)

theorem inR_iff (r : Nat × Nat) (lo hi : Int) : inR r lo hi = true ↔ r.1 ≤ lo ∧ hi ≤ r.2 := by
  simp [inR]

theorem aligned_num (hs : Sat cx ρ) {a : Addr} {n : Nat} (hn : sizeOK n)
    (h : a.aligned cx n = true) : a.num ρ % n = 0 := by
  cases a with
  | abs y =>
    simp only [Addr.aligned, decide_eq_true_eq, Addr.num] at h ⊢
    rcases hn with rfl | rfl | rfl <;> omega
  | base i off =>
    simp only [Addr.aligned, Bool.and_eq_true, decide_eq_true_eq, Addr.num] at h ⊢
    have halign := (hs i).2.2.1
    have : (ρ i).toNat % n = 0 := Nat.mod_eq_zero_of_dvd
      (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h.1) (Nat.dvd_of_mod_eq_zero halign))
    have h2 := h.2
    rcases hn with rfl | rfl | rfl <;> omega

/-- What `ramOK` guarantees about the concrete address. -/
theorem ramOK_conc (hs : Sat cx ρ) {a : Addr} {n : Nat} (hn : sizeOK n) (h : ramOK cx a n = true) :
    ((a.at ρ).toNat : Int) = a.num ρ ∧ a.num ρ % n = 0 ∧
      ((0x02000000 ≤ a.num ρ ∧ a.num ρ + n ≤ 0x02040000) ∨
        (0x03000000 ≤ a.num ρ ∧ a.num ρ + n ≤ 0x03008000)) := by
  simp only [ramOK, Bool.and_eq_true, Bool.or_eq_true, inR_iff, ewram, iwram] at h
  obtain ⟨hal, hr⟩ := h
  have hb := span_bounds hs a n
  have hn0 : 0 < n := by rcases hn with rfl | rfl | rfl <;> omega
  refine ⟨?_, aligned_num hs hn hal, ?_⟩
  · rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact at_toNat hs a n hn0 0x02000000 0x02040000 (by omega) (by omega) h1 h2
    · exact at_toNat hs a n hn0 0x03000000 0x03008000 (by omega) (by omega) h1 h2
  · rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; omega
    · right; omega

end

end SafariRom.Sym
