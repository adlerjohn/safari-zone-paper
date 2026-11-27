import SafariRom.Proof.Mem

/-!
# Tracked cells under reads, writes and forgetting
-/

set_option linter.unusedSimpArgs false

namespace SafariRom.Sym

open Thumb Gba

section
variable {cx : ExCtx} {ρ : Nat → W}

theorem disjoint_conc (hs : Sat cx ρ) {a b : Addr} {n m : Nat}
    (hd : disjoint cx a n b m = true) :
    a.num ρ + n ≤ b.num ρ ∨ b.num ρ + m ≤ a.num ρ := by
  have ha := span_bounds hs a n
  have hb := span_bounds hs b m
  cases a with
  | abs x =>
    simp only [disjoint, decide_eq_true_eq] at hd; omega
  | base i o₁ =>
    cases b with
    | abs y => simp only [disjoint, decide_eq_true_eq] at hd; omega
    | base j o₂ =>
      simp only [disjoint] at hd
      split at hd
      · subst_vars; simp only [decide_eq_true_eq] at hd; simp only [Addr.num]; omega
      · simp only [decide_eq_true_eq] at hd; omega

theorem disjWin_conc (hs : Sat cx ρ) {c : Cell} {w : Win} (hd : disjWin cx c w = true)
    {x : W} (hx : w.Mem ρ x) : (x.toNat : Int) < c.addr.num ρ ∨ c.addr.num ρ + c.size ≤ x.toNat := by
  have hb := span_bounds hs c.addr c.size
  cases w with
  | abs lo hi =>
    simp only [Win.Mem] at hx
    simp only [disjWin, decide_eq_true_eq] at hd; omega
  | base i lo hi =>
    simp only [Win.Mem] at hx
    have := (hs i).1; have := (hs i).2.1
    simp only [disjWin] at hd
    revert hb
    cases hc : c.addr with
    | base j o =>
      intro hb; rw [hc] at hd
      simp only at hd
      split at hd
      · subst_vars; simp only [decide_eq_true_eq] at hd; simp only [Addr.num]; omega
      · simp only [decide_eq_true_eq] at hd; omega
    | abs y =>
      intro hb; rw [hc] at hd
      simp only [decide_eq_true_eq] at hd; omega

/-- A byte address lies in a cell's range. -/
def inCell (c : Cell) (x : W) : Prop := c.addr.num ρ ≤ x.toNat ∧ (x.toNat : Int) < c.addr.num ρ + c.size

/-- A cell's value is unchanged if no byte of it changes. -/
theorem cell_unchanged (hs : Sat cx ρ) {c : Cell} (hok : ramOK cx c.addr c.size = true)
    (hsz : sizeOK c.size) {m m' : Mem}
    (h : ∀ x : W, (x.toNat : Int) ≥ c.addr.num ρ → (x.toNat : Int) < c.addr.num ρ + c.size →
      m' x = m x) :
    readN m' (c.addr.at ρ) c.size = readN m (c.addr.at ρ) c.size := by
  obtain ⟨hx, -, hr⟩ := ramOK_conc hs hsz hok
  apply readN_congr _ _ hsz
  intro j hj
  apply h
  · have : (c.addr.at ρ + BitVec.ofNat 32 j).toNat = (c.addr.at ρ).toNat + j :=
      toNat_add_ofNat (by rcases hr with h | h <;> omega)
    omega
  · have : (c.addr.at ρ + BitVec.ofNat 32 j).toNat = (c.addr.at ρ).toNat + j :=
      toNat_add_ofNat (by rcases hr with h | h <;> omega)
    omega

end

end SafariRom.Sym
