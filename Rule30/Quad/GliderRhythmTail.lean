import Rule30.Quad.GliderFrontierPath

/-! A checked physical crossing with an unrestricted upper continuation. -/
namespace Rule30.Quad.Glider.Rhythm
open Packet Plan.Packed Ruler

private def tailPath : List Frontier.Segment :=
    [.cone 8 5,.cone 8 5,.cone 7 6,.cone 7 4,.cone 10 8,.cone 10 7,
     .cone 14 10,.cone 4 4,.cone 8 9,.cone 7 6,.cone 6 6,.cone 7 6,
     .cone 11 5,.cone 10 5,.cone 6 6,.cone 7 6,.cone 7 6,.cone 9 5,
     .cone 7 6,.cone 12 6,.cone 3 2,.cone 10 7,.cone 7 5,.cone 8 5,
     .cone 7 5,.cone 7 5,.cone 7 6,.cone 8 6,.cone 8 6,.cone 7 5,
     .cone 6 6,.cone 10 5,.cone 6 6,.cone 9 5,.cone 8 6,.cone 9 6,
     .cone 8 6,.cone 8 5,.cone 7 6,.cone 6 5,.cone 6 5,.cone 15 11,
     .cone 9 5,.cone 7 6,.cone 9 5,.cone 11 8,.cone 8 5,.cone 8 6,
     .cone 7 6,.cone 13 5,.cone 7 6,.cone 7 6,.cone 7 6,.cone 7 5,
     .cone 6 6,.cone 8 5,.cone 9 5,.cone 9 5,.cone 7 6,.cone 12 5,
     .cone 6 6,.cone 9 6,.cone 7 6,.cone 12 5,.cone 6 6,.cone 9 5,
     .cone 9 5,.cone 6 6,.cone 7 6,.cone 8 5,.cone 8 5,.cone 11 5,
     .cone 6 6,.cone 10 5,.cone 6 6,.cone 7 6,.cone 7 6,.cone 9 5,
     .cone 6 6,.cone 10 5,.cone 10 5,.cone 6 5,.cone 6 5,.cone 12 7,
     .cone 11 5,.cone 12 5,.cone 8 6,.cone 7 6,.cone 10 5,.cone 11 5,
     .cone 10 5,.cone 11 5,.cone 8 6,.cone 6 6,.cone 11 5,.cone 7 6,
     .cone 7 6,.cone 11 5,.cone 6 6,.cone 11 5,.cone 6 6,.cone 16 5,
     .cone 6 6,.cone 8 5,.cone 7 6,.cone 11 5,.cone 7 6,.cone 9 6,
     .cone 7 6,.cone 7 6,.cone 8 6,.cone 10 6]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
private theorem tailCheck : Frontier.verify 20 0x7d57 6 5 1241
    0x174d5865856ce089c1c5691c51c9d539db3b7abf51d01e0cabc2b821526ddeb86417ba84477f51f1bb99ac75f6aeba6664d3a3e3055d997c006ba1d30cb0f1f826af4e782c2cca554a31c96d8d7052136d33998ffac1fa13cde4d7c22ab6340b40d167eecfcf51dcf5cecd59cc5989a935cdfcbe1a97a9fbd5b14caef523c024cf031003b2f2930548978ec3d8fa2165ff8408a35210d1779a5e13c tailPath=true := by
  decide +kernel

theorem tail {x : Row} {j : Int} (h : Has x j 1241
    0x174d5865856ce089c1c5691c51c9d539db3b7abf51d01e0cabc2b821526ddeb86417ba84477f51f1bb99ac75f6aeba6664d3a3e3055d997c006ba1d30cb0f1f826af4e782c2cca554a31c96d8d7052136d33998ffac1fa13cde4d7c22ab6340b40d167eecfcf51dcf5cecd59cc5989a935cdfcbe1a97a9fbd5b14caef523c024cf031003b2f2930548978ec3d8fa2165ff8408a35210d1779a5e13c) :
    Quiet x j 5 928 ∧ Has (frame x 928) j 20 0x7d57 := by
  have a := Frontier.verified h tailCheck
  rwa [show Frontier.span tailPath=928 by decide +kernel] at a

end Rule30.Quad.Glider.Rhythm
