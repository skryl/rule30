import Rule30.TrackFrontRestart

namespace Rule30.TrackFront.Restart
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short)
open QueueVeto.FuseTrack.Splice (pack left right)
open Coupler.Wicket (Ready Gate fire Low)
open Decision (Prefix)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 440000

/-! Split the kernel reduction at internal nodes to keep memory bounded. -/
set_option maxHeartbeats 22000000

private theorem fork {m n w i : Nat}
    (e : link i≠0 ∧ cap (link i)≤cap i ∧ cap (link i+1)≤cap i)
    (a : check m (n+1) (pack w n 0) (link i)=true)
    (b : check m (n+1) (pack w n 1) (link i+1)=true) :
    check (m+1) n w i=true := by
  rw [check,if_neg e.1,decide_eq_true e.2,a,b] <;> rfl

private theorem chunk1 : check 31 7 62 1=true := by decide +kernel

private theorem chunk5 : check 30 8 126 5=true := by decide +kernel

private theorem chunk7 : check 29 9 254 7=true := by decide +kernel

private theorem chunk13 : check 27 11 510 13=true := by decide +kernel

private theorem chunk15 : check 26 12 1534 15=true := by decide +kernel

private theorem chunk21 : check 23 15 3582 21=true := by decide +kernel

private theorem chunk49 : check 22 16 19966 49=true := by decide +kernel

private theorem chunk53 : check 21 17 52734 53=true := by decide +kernel

private theorem chunk63 : check 16 22 118270 63=true := by decide +kernel

private theorem chunk65 : check 15 23 2215422 65=true := by decide +kernel

private theorem chunk66 : check 15 23 6409726 66=true := by decide +kernel

private theorem chunk64 : check 16 22 2215422 64=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk65
  · exact chunk66

private theorem chunk61 : check 17 21 118270 61=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk63
  · exact chunk64

private theorem chunk113 : check 13 25 1166846 113=true := by decide +kernel

private theorem chunk121 : check 12 26 17944062 121=true := by decide +kernel

private theorem chunk131 : check 7 31 51498494 131=true := by decide +kernel

private theorem chunk133 : check 6 32 1125240318 133=true := by decide +kernel

private theorem chunk134 : check 6 32 3272723966 134=true := by decide +kernel

private theorem chunk132 : check 7 31 1125240318 132=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk133
  · exact chunk134

private theorem chunk129 : check 8 30 51498494 129=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk131
  · exact chunk132

private theorem chunk130 : check 8 30 588369406 130=true := by decide +kernel

private theorem chunk127 : check 9 29 51498494 127=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk129
  · exact chunk130

private theorem chunk128 : check 9 29 319933950 128=true := by decide +kernel

private theorem chunk125 : check 10 28 51498494 125=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk127
  · exact chunk128

private theorem chunk126 : check 10 28 185716222 126=true := by decide +kernel

private theorem chunk123 : check 11 27 51498494 123=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk125
  · exact chunk126

private theorem chunk124 : check 11 27 118607358 124=true := by decide +kernel

private theorem chunk122 : check 12 26 51498494 122=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk123
  · exact chunk124

private theorem chunk114 : check 13 25 17944062 114=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk121
  · exact chunk122

private theorem chunk111 : check 14 24 1166846 111=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk113
  · exact chunk114

private theorem chunk112 : check 14 24 9555454 112=true := by decide +kernel

private theorem chunk109 : check 15 23 1166846 109=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk111
  · exact chunk112

private theorem chunk110 : check 15 23 5361150 110=true := by decide +kernel

private theorem chunk107 : check 16 22 1166846 107=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk109
  · exact chunk110

private theorem chunk108 : check 16 22 3263998 108=true := by decide +kernel

private theorem chunk62 : check 17 21 1166846 62=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk107
  · exact chunk108

private theorem chunk59 : check 18 20 118270 59=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk61
  · exact chunk62

private theorem chunk60 : check 18 20 642558 60=true := by decide +kernel

private theorem chunk57 : check 19 19 118270 57=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk59
  · exact chunk60

private theorem chunk58 : check 19 19 380414 58=true := by decide +kernel

private theorem chunk55 : check 20 18 118270 55=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk57
  · exact chunk58

private theorem chunk197 : check 18 20 249342 197=true := by decide +kernel

private theorem chunk199 : check 17 21 773630 199=true := by decide +kernel

private theorem chunk201 : check 16 22 1822206 201=true := by decide +kernel

private theorem chunk202 : check 16 22 3919358 202=true := by decide +kernel

private theorem chunk200 : check 17 21 1822206 200=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk201
  · exact chunk202

private theorem chunk198 : check 18 20 773630 198=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk199
  · exact chunk200

private theorem chunk195 : check 19 19 249342 195=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk197
  · exact chunk198

private theorem chunk196 : check 19 19 511486 196=true := by decide +kernel

private theorem chunk56 : check 20 18 249342 56=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk195
  · exact chunk196

private theorem chunk54 : check 21 17 118270 54=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk55
  · exact chunk56

private theorem chunk50 : check 22 16 52734 50=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk53
  · exact chunk54

private theorem chunk22 : check 23 15 19966 22=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk49
  · exact chunk50

private theorem chunk19 : check 24 14 3582 19=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk21
  · exact chunk22

private theorem chunk263 : check 23 15 11774 263=true := by decide +kernel

private theorem chunk267 : check 22 16 28158 267=true := by decide +kernel

private theorem chunk268 : check 22 16 60926 268=true := by decide +kernel

private theorem chunk264 : check 23 15 28158 264=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk267
  · exact chunk268

private theorem chunk20 : check 24 14 11774 20=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk263
  · exact chunk264

private theorem chunk17 : check 25 13 3582 17=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk19
  · exact chunk20

private theorem chunk305 : check 24 14 7678 305=true := by decide +kernel

private theorem chunk317 : check 23 15 15870 317=true := by decide +kernel

private theorem chunk323 : check 20 18 32254 323=true := by decide +kernel

private theorem chunk327 : check 18 20 163326 327=true := by decide +kernel

private theorem chunk328 : check 18 20 687614 328=true := by decide +kernel

private theorem chunk325 : check 19 19 163326 325=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk327
  · exact chunk328

private theorem chunk326 : check 19 19 425470 326=true := by decide +kernel

private theorem chunk324 : check 20 18 163326 324=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk325
  · exact chunk326

private theorem chunk321 : check 21 17 32254 321=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk323
  · exact chunk324

private theorem chunk322 : check 21 17 97790 322=true := by decide +kernel

private theorem chunk319 : check 22 16 32254 319=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk321
  · exact chunk322

private theorem chunk320 : check 22 16 65022 320=true := by decide +kernel

private theorem chunk318 : check 23 15 32254 318=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk319
  · exact chunk320

private theorem chunk306 : check 24 14 15870 306=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk317
  · exact chunk318

private theorem chunk18 : check 25 13 7678 18=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk305
  · exact chunk306

private theorem chunk16 : check 26 12 3582 16=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk17
  · exact chunk18

private theorem chunk14 : check 27 11 1534 14=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk15
  · exact chunk16

private theorem chunk11 : check 28 10 510 11=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk13
  · exact chunk14

private theorem chunk12 : check 28 10 1022 12=true := by decide +kernel

private theorem chunk8 : check 29 9 510 8=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk11
  · exact chunk12

private theorem chunk6 : check 30 8 254 6=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk7
  · exact chunk8

private theorem chunk2 : check 31 7 126 2=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk5
  · exact chunk6

theorem checked : check 32 6 62 0=true := by
  refine fork (by decide +kernel) ?_ ?_
  · exact chunk1
  · exact chunk2

theorem peak : cap 0=30 := by decide +kernel

end Rule30.TrackFront.Restart
