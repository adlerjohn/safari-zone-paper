import Safari.Statement.Random

/-!
# Checkpoints reached partway through an encounter (statement)

`MainStatementTable` and `MainStatementRandom` start each strategy at a
checkpoint with an empty history.  A player who reaches a checkpoint partway
through an encounter remembers how they got there and might act on it, for
example "I have already thrown two rocks, so bait now".
`MainStatementHistory` says that this cannot help.

`Reach maxHP h s` says that, from a fresh encounter, the game can be in hidden
state `s` after the observation history `h`: each turn's draws are possible
ones, and the actions are those recorded in `h`, whatever strategy chose them.
`AtCheckpoint h` says that the history is empty or ends with the message
"watching", so the next turn is a checkpoint.  At such a point:

* the hidden state is the checkpoint state `checkpoint n F`, where `n` and `F`
  are the ball count and catch factor that a table player computes from the
  observations (`ctrlStep`), so the player knows the hidden state exactly;
* if `F ∈ {2, 3}`, no strategy, deterministic or randomized, captures within
  any number of further turns with probability above that of the table
  player continuing from there, whatever it does with the history.
-/

namespace Safari

/-- The hidden states the game can be in after an observation history, from a
fresh encounter. -/
inductive Reach (maxHP : Nat) : List Obs → SafariState → Prop
  | init : Reach maxHP [] (initState chansey 30)
  | step {h : List Obs} {s : SafariState} {a : Act} {d : Draws} {o : Obs}
      {s' : SafariState} :
      Reach maxHP h s → specTurn chansey maxHP s a d = .cont o s' →
        Reach maxHP (h ++ [o]) s'

/-- The next turn is a checkpoint: the history is empty or its last message is
"watching". -/
def AtCheckpoint (h : List Obs) : Prop := ∀ o ∈ h.getLast?, o.msg = .watching

/-- What a table player keeps track of after the history `h`. -/
def ctrlAfter (h : List Obs) : Ctrl := h.foldl ctrlStep ctrlStart

/-- **The past does not help at a checkpoint.** -/
def MainStatementHistory : Prop :=
  ∀ maxHP : Nat, 1 ≤ maxHP → maxHP < 65536 →
    ∀ (h₀ : List Obs) (s : SafariState), Reach maxHP h₀ s → AtCheckpoint h₀ →
      s = checkpoint (ctrlAfter h₀).balls (ctrlAfter h₀).factor ∧
      ((ctrlAfter h₀).factor = 2 ∨ (ctrlAfter h₀).factor = 3 →
        (∀ (σ : Strategy) (T : Nat),
            capW (specTurn chansey maxHP) σ T h₀ s ≤
              capW (specTurn chansey maxHP) tableStrategy Tmax h₀ s) ∧
        (∀ (σ : RStrategy) (T : Nat),
            capR (specTurn chansey maxHP) σ T h₀ s ≤
              ((capW (specTurn chansey maxHP) tableStrategy Tmax h₀ s : ℚ) : ℝ)))

end Safari
