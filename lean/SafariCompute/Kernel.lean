import SafariCompute.Context

/-!
# Closed-form transition kernel

Exact per-turn probabilities for the Chansey encounter, in closed form.  The
proof side (`Safari.Bound.Kernel`) shows that they equal the draw-counting
definitions `rew` / `kern` of the generic theory; the certificate checker uses
only these closed forms.
-/

namespace Safari

/-- `#{x < 65536 : x % 100 < K}` in closed form (65536 = 655·100 + 36). -/
def fleeLevelCnt (K : Nat) : Nat :=
  if K ≤ 36 then 656 * K
  else if K ≤ 100 then 656 * 36 + 655 * (K - 36)
  else 65536

/-- Number of the 65536 draws for which the mon flees from state `s`. -/
def fleeCnt (s : SafariState) : Nat := fleeLevelCnt (u8 (fleeLevel s * 5))

/-- Survival probability of the flee roll. -/
def surv (s : SafariState) : Rat := ((65536 - fleeCnt s : Nat) : Rat) / 65536

/-- The odds byte of a Safari Ball at full HP (independent of the HP stat). -/
def oddsC (F : Nat) : Nat := ballOdds F 1

/-- Whether a ball from catch factor `F` takes the shake-check path. -/
def shakePath (F : Nat) : Bool :=
  decide (oddsC F ≤ 254 ∧ oddsC F ≠ 0 ∧ shakeRoot (oddsC F) ≠ 0)

/-- Shake threshold at catch factor `F`. -/
def thr (F : Nat) : Nat := shakeThreshold (oddsC F)

/-- Probability that exactly `j < 4` shake checks pass before one fails. -/
def pShake (b : Nat) (j : Nat) : Rat :=
  ((b ^ j * (65536 - b) * 65536 ^ (3 - j) : Nat) : Rat) / 65536 ^ 4

/-- Probability that all four shake checks pass. -/
def pCatch (b : Nat) : Rat := ((b ^ 4 : Nat) : Rat) / 65536 ^ 4

/-- Probability of the roll `r % 5 = m` (65536 = 13107·5 + 1). -/
def rollP (m : Nat) : Rat := if m = 0 then 13108 / 65536 else 13107 / 65536

/-- Probability that a turn from value `v` of context `c` ends in capture
(or in unmodelled behaviour). -/
def rewF (c : Ctx) (v : Fin 6) (a : Act) : Rat :=
  match a with
  | .ball =>
    if c.n = 0 then 1
    else if shakePath c.F then pCatch (thr c.F)
    else 1
  | _ => 0

/-- Successor of a ball turn on the shake path: state and message. -/
def ballSucc (c : Ctx) (v : Fin 6) : SafariState × Msg :=
  let s := emb c v
  watchesCarefully chansey { s with balls := s.balls - 1 }

/-- Successor of a bait turn with roll `m`. -/
def baitSucc (c : Ctx) (v : Fin 6) (m : Nat) : SafariState × Msg :=
  watchesCarefully chansey (throwBait (emb c v) m)

/-- Successor of a rock turn with roll `m`. -/
def rockSucc (c : Ctx) (v : Fin 6) (m : Nat) : SafariState × Msg :=
  watchesCarefully chansey (throwRock (emb c v) m)

/-- Transition weight from value `v` of context `c` to value `v'` of context
`next c a o`, with observation `o`, in closed form. -/
def kernF (c : Ctx) (v : Fin 6) (a : Act) (o : Obs) (v' : Fin 6) : Rat :=
  match a with
  | .run => 0
  | .ball =>
    if 2 ≤ c.n ∧ shakePath c.F = true then
      match o.shakes with
      | some j =>
        if (⟨.ball, some j, (ballSucc c v).2⟩ : Obs) = o ∧
            idx (next c .ball o) (ballSucc c v).1 = v'
        then pShake (thr c.F) j.val * surv (emb c v) else 0
      | none => 0
    else 0
  | .bait =>
    surv (emb c v) * (List.range 5).foldr (fun m acc =>
      (if (⟨.bait, none, (baitSucc c v m).2⟩ : Obs) = o ∧ idx (next c .bait o) (baitSucc c v m).1 = v'
        then rollP m else 0) + acc) 0
  | .rock =>
    surv (emb c v) * (List.range 5).foldr (fun m acc =>
      (if (⟨.rock, none, (rockSucc c v m).2⟩ : Obs) = o ∧ idx (next c .rock o) (rockSucc c v m).1 = v'
        then rollP m else 0) + acc) 0

/-- Shake-independent part of a ball transition: weight of message `m` and next
value `v'` (the full weight for `j` shakes is `pShake (thr c.F) j` times this). -/
def kernQ (c : Ctx) (v : Fin 6) (m : Msg) (v' : Fin 6) : Rat :=
  if 2 ≤ c.n ∧ shakePath c.F = true ∧ (ballSucc c v).2 = m ∧
      idx (next c .ball ⟨.ball, some 0, m⟩) (ballSucc c v).1 = v'
  then surv (emb c v) else 0

end Safari
