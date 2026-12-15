import Rule30.DoubleTapeQuadPatch
import Rule30.DoubleTapeQuadPeriod

/-!
Four stationary states with a programmable five-state payload.
`Quad.Loop.send` supplies the physical transfer, `Stream.execute`
chains any infinite stream, `Stream.Patch.correct` handles a finite
program with arbitrary tails, and `Stream.Repeats.run` computes
a finite encoding for ultimately periodic loops.
-/
