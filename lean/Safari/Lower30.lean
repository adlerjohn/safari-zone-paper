import Safari.Lower.Proof

/-!
# The table strategy's exact value (by `native_decide`)
-/

namespace Safari

theorem lower30_ok : checkLower genLower Tmax = true := by
  native_decide

/-- **Lower bound (spec level).** The lookup-table strategy captures a fresh
Chansey with 30 Safari Balls with probability exactly `Vstar`, for every HP
stat and every horizon of at least `Tmax` turns. -/
theorem lower_spec (maxHP : ℕ) (hHP : 1 ≤ maxHP) (T : ℕ) (hT : Tmax ≤ T) :
    capW (specTurn chansey maxHP) tableStrategy T [] (initState chansey 30) = Vstar :=
  lower_of_check hHP lower30_ok T hT

end Safari
