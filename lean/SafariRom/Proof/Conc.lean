import SafariRom.Proof.Exec

/-!
# What an abstract state means

`Conc cx ρ rest A g ram0`: the concrete GBA state `g` is described by the
abstract state `A`, given values `ρ` of the symbols (satisfying their
constraints, `Sat`), the draws after `A`'s (`rest`), and the RAM `ram0` at the
start of the run (for the frame property).
-/

set_option linter.unusedSimpArgs false

namespace SafariRom.Sym

open Thumb Gba

section
variable (cx : ExCtx) (ρ : Nat → W)

def SymInfo.Sat (si : SymInfo) (w : W) : Prop :=
  si.lo ≤ w.toNat ∧ w.toNat ≤ si.hi ∧ w.toNat % si.align = 0 ∧
    (∀ m k, si.res = some (m, k) → w.toNat % m = k) ∧ w &&& si.zmask = 0

def Sat : Prop := ∀ i, (cx.sym i).Sat (ρ i)

def AV.Holds : AV → W → Prop
  | .val w, x => x = w
  | .lin i k off, x => x = k * ρ i + off
  | .rng lo len, x => lo ≤ x.toNat ∧ x.toNat < lo + len
  | .top, _ => True

def Addr.at : Addr → W
  | .abs a => BitVec.ofNat 32 a
  | .base i off => ρ i + BitVec.ofInt 32 off

def Win.Mem : Win → W → Prop
  | .abs lo hi, a => lo ≤ a.toNat ∧ a.toNat < hi
  | .base i lo hi, a => (ρ i).toNat + lo ≤ (a.toNat : Int) ∧ (a.toNat : Int) < (ρ i).toNat + hi

def sizeOK (n : Nat) : Prop := n = 1 ∨ n = 2 ∨ n = 4

structure Conc (rest : List Nat) (A : AState) (g : GState) (ram0 : Mem) : Prop where
  regs : ∀ j : Fin 16, j ≠ 15 → (A.regs j).Holds ρ (g.cpu.r j)
  pc : A.pc.Holds ρ (g.cpu.r 15)
  n : ∀ b, A.n = some b → g.cpu.n = b
  z : ∀ b, A.z = some b → g.cpu.z = b
  c : ∀ b, A.c = some b → g.cpu.c = b
  v : ∀ b, A.v = some b → g.cpu.v = b
  cells : ∀ c ∈ A.cells, ramOK cx c.addr c.size = true ∧ sizeOK c.size ∧
    c.val.Holds ρ (readN g.cpu.ram (c.addr.at ρ) c.size)
  draws : g.draws = A.draws.map (fun i => (ρ i).toNat) ++ rest
  frame : ∀ a, (∀ w ∈ A.ws, ¬ w.Mem ρ a) → g.cpu.ram a = ram0 a

end

/-! ## Abstract arithmetic is sound -/

section
variable {ρ : Nat → W}

@[simp] theorem holds_top (x : W) : AV.top.Holds ρ x := trivial
@[simp] theorem holds_val (w x : W) : (AV.val w).Holds ρ x ↔ x = w := Iff.rfl

theorem holds_mkLin {i : Nat} {k off x : W} (h : x = k * ρ i + off) : (mkLin i k off).Holds ρ x := by
  unfold mkLin; split
  · subst_vars; simp [AV.Holds]
  · exact h

theorem holds_rng_add {lo len : Nat} {x y : W} (h : lo + y.toNat + len ≤ two32)
    (hx : lo ≤ x.toNat ∧ x.toNat < lo + len) :
    (AV.rng (lo + y.toNat) len).Holds ρ (x + y) := by
  have : x.toNat + y.toNat < 2 ^ 32 := by simp [two32] at h; omega
  simp only [AV.Holds]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt this]; omega

theorem holds_avAdd {a b : AV} {x y : W} (ha : a.Holds ρ x) (hb : b.Holds ρ y) :
    (avAdd a b).Holds ρ (x + y) := by
  cases a with
  | val a =>
    simp only [AV.Holds] at ha; subst ha
    cases b with
    | val b => simp only [AV.Holds] at hb; subst hb; simp [avAdd, AV.Holds]
    | lin j k o => simp only [AV.Holds] at hb; subst hb; simp only [avAdd, AV.Holds]; grind
    | rng lo len =>
      simp only [avAdd]; split
      · rename_i h; rw [BitVec.add_comm]; exact holds_rng_add h hb
      · trivial
    | top => trivial
  | lin i k o =>
    simp only [AV.Holds] at ha; subst ha
    cases b with
    | val b => simp only [AV.Holds] at hb; subst hb; simp only [avAdd, AV.Holds]; grind
    | lin j k₂ o₂ =>
      simp only [AV.Holds] at hb; subst hb; simp only [avAdd]; split
      · subst_vars; apply holds_mkLin; grind
      · trivial
    | rng _ _ => trivial
    | top => trivial
  | rng lo len =>
    cases b with
    | val b =>
      simp only [AV.Holds] at hb; subst hb; simp only [avAdd]; split
      · rename_i h; exact holds_rng_add h ha
      · trivial
    | _ => trivial
  | top => trivial

theorem holds_avSub {a b : AV} {x y : W} (ha : a.Holds ρ x) (hb : b.Holds ρ y) :
    (avSub a b).Holds ρ (x - y) := by
  cases a with
  | val a =>
    simp only [AV.Holds] at ha; subst ha
    cases b with
    | val b => simp only [AV.Holds] at hb; subst hb; simp [avSub, AV.Holds]
    | lin j k o => simp only [AV.Holds] at hb; subst hb; simp only [avSub]; apply holds_mkLin; grind
    | _ => trivial
  | lin i k o =>
    simp only [AV.Holds] at ha; subst ha
    cases b with
    | val b => simp only [AV.Holds] at hb; subst hb; simp only [avSub, AV.Holds]; grind
    | lin j k₂ o₂ =>
      simp only [AV.Holds] at hb; subst hb; simp only [avSub]; split
      · subst_vars; apply holds_mkLin; grind
      · trivial
    | _ => trivial
  | _ => cases b <;> trivial

theorem holds_avMul {a b : AV} {x y : W} (ha : a.Holds ρ x) (hb : b.Holds ρ y) :
    (avMul a b).Holds ρ (x * y) := by
  cases a with
  | val a =>
    simp only [AV.Holds] at ha; subst ha
    cases b with
    | val b => simp only [AV.Holds] at hb; subst hb; simp [avMul, AV.Holds]
    | lin j k o => simp only [AV.Holds] at hb; subst hb; simp only [avMul]; apply holds_mkLin; grind
    | _ => trivial
  | lin i k o =>
    simp only [AV.Holds] at ha; subst ha
    cases b with
    | val b => simp only [AV.Holds] at hb; subst hb; simp only [avMul]; apply holds_mkLin; grind
    | _ => trivial
  | _ => cases b <;> trivial

theorem holds_avShl {a : AV} {x : W} (n : Nat) (ha : a.Holds ρ x) :
    (avShl a n).Holds ρ (x <<< n) := by
  cases a with
  | val w => simp only [AV.Holds] at ha; subst ha; simp [avShl, AV.Holds]
  | lin i k o =>
    simp only [AV.Holds] at ha; subst ha; simp only [avShl]; apply holds_mkLin
    simp only [BitVec.shiftLeft_eq_mul_twoPow]; grind
  | _ => trivial

theorem shl_shr_of_lt (y : W) (n : Nat) (h : y.toNat < 2 ^ (32 - n)) (hn : n ≤ 32) :
    (y <<< n) >>> n = y := by
  apply BitVec.eq_of_toNat_eq
  have h2 : y.toNat * 2 ^ n < 2 ^ 32 := by
    calc y.toNat * 2 ^ n < 2 ^ (32 - n) * 2 ^ n := Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos n)
      _ = 2 ^ 32 := by rw [← Nat.pow_add]; congr 1; omega
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt h2]
  exact Nat.mul_div_cancel _ (Nat.two_pow_pos n)

theorem holds_avShr {cx : ExCtx} (hs : Sat cx ρ) {a : AV} {x : W} (n : Nat) (hn : n ≤ 32)
    (ha : a.Holds ρ x) : (avShr cx a n).Holds ρ (x >>> n) := by
  cases a with
  | val w => simp only [AV.Holds] at ha; subst ha; simp [avShr, AV.Holds]
  | lin i k o =>
    simp only [AV.Holds] at ha; subst ha; simp only [avShr]; split
    · rename_i h
      obtain ⟨ho, hk, hlt⟩ := h
      subst ho
      have hx := (hs i).2.1
      have hle : (k >>> n).toNat * (ρ i).toNat < 2 ^ (32 - n) :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hx) hlt
      have hm : ((k >>> n) * ρ i).toNat < 2 ^ (32 - n) := by
        rw [BitVec.toNat_mul]
        exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hle
      simp only [AV.Holds]
      have e : k * ρ i + 0 = ((k >>> n) * ρ i) <<< n := by
        rw [show k * ρ i = (k >>> n <<< n) * ρ i by rw [hk]]
        simp only [BitVec.shiftLeft_eq_mul_twoPow]; grind
      rw [e, shl_shr_of_lt _ n hm hn]; simp
    · trivial
  | rng _ _ => trivial
  | top => trivial

end

end SafariRom.Sym
