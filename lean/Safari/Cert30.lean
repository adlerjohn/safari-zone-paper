import Safari.Bound.Cert
import Safari.Statement.Table
import Safari.Lower.Rows

/-!
# The 30-ball checks (by `native_decide`)

`certData 30` runs the (unverified) full-information solver and the
branch-and-bound solver; `checkCert` re-verifies everything by exact
arithmetic.  `genLowerRows 30` explores the table strategy from each of the
table's 60 checkpoints, and `checkRows` checks those values against the
certificate.  Both checks run in a single `native_decide`, so that the
certificate data is computed once.
-/

namespace Safari

/-- The certificate for a fresh 30-ball encounter. -/
def cert30 : CertData := certData 30

/-- Both 30-ball checks, sharing one evaluation of the certificate data. -/
def check30 : Bool :=
  let d := cert30
  checkCert 30 d.T d.M d.V Vstar && checkRows 30 (genLowerRows 30) d.M Tmax

theorem check30_ok : check30 = true := by
  native_decide

theorem cert30_ok : checkCert 30 cert30.T cert30.M cert30.V Vstar = true := by
  have h := check30_ok
  simp only [check30, Bool.and_eq_true] at h
  exact h.1

theorem rows30_ok : checkRows 30 (genLowerRows 30) cert30.M Tmax = true := by
  have h := check30_ok
  simp only [check30, Bool.and_eq_true] at h
  exact h.2

/-- **Upper bound (spec level).** For every Chansey HP stat, no observable
strategy captures a fresh Chansey with 30 Safari Balls with probability above
`Vstar`, within any number of turns. -/
theorem upper_spec (maxHP : ℕ) (hHP : 1 ≤ maxHP) (σ : Strategy) (T : ℕ) :
    capW (specTurn chansey maxHP) σ T [] (initState chansey 30) ≤ Vstar :=
  upper_of_check hHP cert30_ok σ T

end Safari
