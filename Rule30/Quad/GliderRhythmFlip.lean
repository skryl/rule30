import Rule30.Quad.GliderFrontierPath

/-! A checked physical crossing with an unrestricted upper continuation. -/
namespace Rule30.Quad.Glider.Rhythm
open Packet Plan.Packed Ruler

private def flipPath : List Frontier.Segment :=
    [.cone 8 6,.cone 8 6,.cone 8 5,.cone 8 6,.cone 8 6,.cone 10 5,
     .cone 10 5,.cone 6 6,.cone 7 5,.cone 8 5,.cone 6 6,.cone 10 5,
     .cone 10 5,.cone 10 7,.cone 7 6,.cone 8 5,.cone 7 6,.cone 9 5,
     .cone 7 6,.cone 8 6,.cone 9 5,.cone 8 6,.cone 8 6,.cone 10 5,
     .cone 8 8,.cone 8 6,.cone 10 6,.cone 8 8,.cone 9 5,.cone 8 6,
     .cone 6 6,.cone 13 5,.cone 8 6,.cone 7 6,.cone 8 6,.cone 7 6,
     .cone 12 5,.cone 7 6,.cone 7 6,.cone 11 5,.cone 9 5,.cone 9 5,
     .cone 9 5,.cone 7 6,.cone 8 6,.cone 9 5,.cone 8 6,.cone 8 6,
     .cone 8 6,.cone 9 5,.cone 9 5,.cone 8 6,.cone 7 6,.cone 7 6,
     .cone 7 6,.cone 7 6,.cone 8 5,.cone 8 5,.cone 9 5,.cone 7 6,
     .cone 8 5,.cone 7 6,.cone 7 5,.cone 8 6,.cone 7 6,.cone 12 5,
     .cone 8 6,.cone 11 5,.cone 7 6,.cone 9 5,.cone 7 6,.cone 6 6,
     .cone 10 5,.cone 11 5,.cone 7 6,.cone 7 6,.cone 11 5,.cone 7 6,
     .cone 11 5,.cone 7 6,.cone 10 5,.cone 7 5,.cone 7 6,.cone 7 6,
     .cone 6 6,.cone 11 5,.cone 9 5,.cone 10 5,.cone 8 5,.cone 7 5,
     .cone 8 5,.cone 12 5,.cone 7 6,.cone 10 5,.cone 6 6,.cone 9 5,
     .cone 10 5,.cone 6 6,.cone 13 5,.cone 6 6,.cone 7 6,.cone 7 6,
     .cone 7 6,.cone 8 5,.cone 8 5,.cone 9 5,.cone 7 6,.cone 8 5,
     .cone 7 6,.cone 7 5,.cone 8 6,.cone 7 6,.cone 12 5,.cone 8 6,
     .cone 11 5,.cone 7 6,.cone 9 5,.cone 7 6,.cone 6 6,.cone 10 5,
     .cone 11 5,.cone 7 6,.cone 7 6,.cone 11 5,.cone 7 6,.cone 11 5,
     .cone 7 6,.cone 10 5,.cone 7 5,.cone 7 6,.cone 7 6,.cone 6 6,
     .cone 11 5,.cone 10 5,.cone 10 5,.cone 10 5,.cone 10 5,.cone 10 5,
     .cone 7 5]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
private theorem flipCheck : Frontier.verify 5 0x17 6 4 1551
    0x3a365b53b4ea5111f39ab3ef18402a94ac4d80dd3ef9851235cd5e7c69b1fd40abbc3bafced21dbd2f05d25c1ea39ff3fcd61a5e63ad8565d6b4ea05f736bc18bf8f132f2da4fd3c67dbb3dc3c7cf2803677624e0fff7795c9cff0778d58b45598e6b5ddc842a84a5c0ffaad6a0e2fe23912c0ddb8ce34b20ac5c954b6a7c32862a725cfb062bcf522fb4509a14926eee1b479ebaa90f96cc15270378c9054c86f291582cf6b2520e187c16930b1dfce16a601a2d0ee8d544611a913d5792b865ecb flipPath=true := by
  decide +kernel

theorem flip {x : Row} {j : Int} (h : Has x j 1551
    0x3a365b53b4ea5111f39ab3ef18402a94ac4d80dd3ef9851235cd5e7c69b1fd40abbc3bafced21dbd2f05d25c1ea39ff3fcd61a5e63ad8565d6b4ea05f736bc18bf8f132f2da4fd3c67dbb3dc3c7cf2803677624e0fff7795c9cff0778d58b45598e6b5ddc842a84a5c0ffaad6a0e2fe23912c0ddb8ce34b20ac5c954b6a7c32862a725cfb062bcf522fb4509a14926eee1b479ebaa90f96cc15270378c9054c86f291582cf6b2520e187c16930b1dfce16a601a2d0ee8d544611a913d5792b865ecb) :
    Quiet x j 4 1159 ∧ Has (frame x 1159) j 5 0x17 := by
  have a := Frontier.verified h flipCheck
  rwa [show Frontier.span flipPath=1159 by decide +kernel] at a

end Rule30.Quad.Glider.Rhythm
