import Rule30.TrackFlagWalkPredecessor

/-! A three-site stationary-step test. If the actual speed is one,
the current three bits must be compatible with an eastern extension
of the preceding three bits. At both opening pauses of a winning
trial, no such extension exists. At each step two unknown boundary
bits determine the earlier row, so the larger cone takes only
256 boundary assignments to check. -/
namespace Rule30.TrackFlag.Walk
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def stopped (a b c u v w : Bool) :=
  (u != localRule a b c) || (if c then v == b else (v != b) && !w)

theorem noStep (a b c d e : Bool) :
    stopped a b c (localRule a b c) (localRule b c d) (localRule c d e)=false := by
  decide +revert

theorem steep (a b c u v w : Bool) (h : v=localRule a b c) (d : u≠v) :
    stopped a b c u v w=true := by
  rw [stopped,←h,bne_iff_ne.mpr d,Bool.true_or]

theorem table2 (b6 b7 a8 a9 : Bool) :
    let b5 := localRule true b6 b7
    let b4 := localRule true b5 b6
    let b3 := localRule true b4 b5
    let b2 := localRule true b3 b4
    let b1 := localRule true b2 b3
    let b0 := localRule true b1 b2
    let a7 := localRule b7 a8 a9
    let a6 := localRule b6 a7 a8
    let a5 := localRule b5 a6 a7
    let a4 := localRule b4 a5 a6
    let a3 := localRule b3 a4 a5
    let a2 := localRule b2 a3 a4
    let a1 := localRule b1 a2 a3
    stopped a1 a2 a3 b0 b1 b2=true := by
  decide +revert +kernel

theorem table4 (d10 d11 c12 c13 b14 b15 a16 a17 : Bool) :
    let d9 := localRule true d10 d11
    let d8 := localRule true d9 d10
    let d7 := localRule true d8 d9
    let d6 := localRule true d7 d8
    let d5 := localRule true d6 d7
    let d4 := localRule true d5 d6
    let d3 := localRule true d4 d5
    let d2 := localRule true d3 d4
    let d1 := localRule true d2 d3
    let d0 := localRule true d1 d2
    let c11 := localRule d11 c12 c13
    let c10 := localRule d10 c11 c12
    let c9 := localRule d9 c10 c11
    let c8 := localRule d8 c9 c10
    let c7 := localRule d7 c8 c9
    let c6 := localRule d6 c7 c8
    let c5 := localRule d5 c6 c7
    let c4 := localRule d4 c5 c6
    let c3 := localRule d3 c4 c5
    let c2 := localRule d2 c3 c4
    let c1 := localRule d1 c2 c3
    let c0 := localRule d0 c1 c2
    let b13 := localRule c13 b14 b15
    let b12 := localRule c12 b13 b14
    let b11 := localRule c11 b12 b13
    let b10 := localRule c10 b11 b12
    let b9 := localRule c9 b10 b11
    let b8 := localRule c8 b9 b10
    let b7 := localRule c7 b8 b9
    let b6 := localRule c6 b7 b8
    let b5 := localRule c5 b6 b7
    let b4 := localRule c4 b5 b6
    let b3 := localRule c3 b4 b5
    let b2 := localRule c2 b3 b4
    let b1 := localRule c1 b2 b3
    let b0 := localRule c0 b1 b2
    let a15 := localRule b15 a16 a17
    let a14 := localRule b14 a15 a16
    let a13 := localRule b13 a14 a15
    let a12 := localRule b12 a13 a14
    let a11 := localRule b11 a12 a13
    let a10 := localRule b10 a11 a12
    let a9 := localRule b9 a10 a11
    let a8 := localRule b8 a9 a10
    let a7 := localRule b7 a8 a9
    let a6 := localRule b6 a7 a8
    let a5 := localRule b5 a6 a7
    let a4 := localRule b4 a5 a6
    let a3 := localRule b3 a4 a5
    let a2 := localRule b2 a3 a4
    let a1 := localRule b1 a2 a3
    stopped a1 a2 a3 b0 b1 b2=true := by
  decide +revert +kernel

end Rule30.TrackFlag.Walk
