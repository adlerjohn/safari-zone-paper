import Safari.Bound.Cert
import Safari.Statement.Table

/-!
# The 30-ball certificate check (by `native_decide`)

`certData 30` runs the (unverified) full-information solver and the
branch-and-bound solver; `checkCert` re-verifies everything by exact
arithmetic.  This is the only use of `native_decide` in the upper bound.
-/

namespace Safari

/-- The certificate for a fresh 30-ball encounter. -/
def cert30 : CertData := certData 30

theorem cert30_ok : checkCert 30 cert30.T cert30.M cert30.V Vstar = true := by
  native_decide

/-- **Upper bound (spec level).** For every Chansey HP stat, no observable
strategy captures a fresh Chansey with 30 Safari Balls with probability above
`Vstar`, within any number of turns. -/
theorem upper_spec (maxHP : ℕ) (hHP : 1 ≤ maxHP) (σ : Strategy) (T : ℕ) :
    capW (specTurn chansey maxHP) σ T [] (initState chansey 30) ≤ Vstar :=
  upper_of_check hHP cert30_ok σ T

end Safari
