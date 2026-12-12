import SafariCompute
open Safari

def toF (q : Rat) : Float := (Float.ofInt (q.num * 1000000000 / q.den)) / 1e9

def main (args : List String) : IO Unit := do
  let N := (args.headD "10").toNat!
  let t0 ← IO.monoMsNow
  let T := buildKTab N
  let V := solveFull N kernF
  IO.println s!"table+full done: Vfull(root)={toF (vfL V ⟨N, chanseyF0, .bt⟩ 0)} ({(← IO.monoMsNow) - t0} ms)"
  let t1 ← IO.monoMsNow
  let M := bbSolve N (kernT T) (kernQT T) V
  let root := (M.get? (⟨N, chanseyF0, .bt⟩, rootBel)).getD 0
  IO.println s!"solve done: root={toF root} memo={M.size} ({(← IO.monoMsNow) - t1} ms)"
  let t2 ← IO.monoMsNow
  let ok := checkCert N T M V 1
  IO.println s!"check={ok} ({(← IO.monoMsNow) - t2} ms)"
