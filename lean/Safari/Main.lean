import Safari.Cert30
import Safari.Lower30

/-!
# The main theorem (spec level)

`MainStatementSpec` (in `Safari/Statement/Main.lean`) holds: no observable
strategy beats `Vstar`, and the lookup table attains it.
-/

namespace Safari

theorem main_spec : MainStatementSpec := fun maxHP hHP _ =>
  ⟨fun σ T => upper_spec maxHP hHP σ T, fun T hT => lower_spec maxHP hHP T hT⟩

end Safari
