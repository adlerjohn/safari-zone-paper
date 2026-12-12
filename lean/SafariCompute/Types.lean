/-!
# Core types of the Safari encounter

Shared by the trusted statement (`Safari.Statement.*`) and the computational
code (`SafariCompute.*`).  Mathlib-free so that it can be precompiled.
-/

namespace Safari

/-- The player's four menu choices in a Safari battle (BALL / BAIT / ROCK / RUN). -/
inductive Act
  | ball
  | bait
  | rock
  | run
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- The end-of-turn message chosen by `HandleAction_WatchesCarefully`
(`B_MSG_MON_WATCHING`, `B_MSG_MON_EATING`, `B_MSG_MON_ANGRY`). -/
inductive Msg
  | watching
  | eating
  | angry
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- Everything the player observes about a turn that did not end the encounter:
the action taken, the number of shakes of a failed ball (`none` for bait/rock),
and the end-of-turn message. -/
structure Obs where
  act : Act
  shakes : Option (Fin 4)
  msg : Msg
  deriving DecidableEq, Repr, Hashable

/-- The 16-bit `Random()` outputs consumed by one turn, as a 5-tuple
`(flee, d₁, d₂, d₃, d₄)`: the first is the wild Pokémon's flee roll; `d₁ … d₄` are
the four shake checks of a ball, and `d₁` is the amount roll of a bait or rock.
Unused draws are irrelevant under the i.i.d. idealization (assumption A1). -/
abbrev Draws := Fin 65536 × Fin 65536 × Fin 65536 × Fin 65536 × Fin 65536

/-- Result of one turn. `stuck` marks behaviour the model does not cover; the
statement counts it as a capture, so it can only make the upper bound harder. -/
inductive Step (S : Type)
  | caught
  | over
  | stuck
  | cont (o : Obs) (s : S)
  deriving DecidableEq

/-- A deterministic observable strategy: the next action as a function of
everything observed so far. -/
abbrev Strategy := List Obs → Act

end Safari
