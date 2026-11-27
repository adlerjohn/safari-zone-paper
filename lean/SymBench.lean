import SafariRom.SymCheck

/-! Native benchmark of the symbolic checkers (not part of the proof). -/

open SafariRom.Sym

def timed (name : String) (f : Unit → Bool) : IO Unit := do
  let t0 ← IO.monoMsNow
  let r := f ()
  IO.println s!"{name}: {r} ({(← IO.monoMsNow) - t0} ms)"

def main (args : List String) : IO Unit := do
  let all := args.isEmpty
  if all || args.contains "routines" then
    timed "flee" fun _ => checkFlee ()
    timed "bait" fun _ => checkBait ()
    timed "rock" fun _ => checkRock ()
    timed "watch" fun _ => checkWatch ()
    timed "throw" fun _ => checkThrow ()
    timed "ball" fun _ => checkBall ()
  if all || args.contains "umod" then timed "umod contract" fun _ => checkUmod ()
  if all || args.contains "div" then timed "div contract" fun _ => checkDiv ()
