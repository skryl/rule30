import Rule30.PentaTollEyeLatchExact
import Rule30.PentaTollEyeLatchPairBits

namespace Rule30.Penta.Toll.EyeLatch
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 290000
set_option maxRecDepth 9000
set_option Elab.async false

/-- In all four experiments, the initial packet and only that packet
varies. Read the results at exactly the original control and data sites. -/
theorem initial (q b : Bool) : Packet.Has (board q b) 0 8 (word q b) :=
  take (k:=139074) (packed q b) (by decide) (by decide)
    (by cases q <;> cases b <;> decide +kernel)

theorem twoTurns (q b : Bool) :
    let x := board q b
    pairAt x 0=(q,b) ∧
    run x 69193 220=b ∧ pairAt x 69537=(q,b) ∧
    run x 138730 220=q ∧ pairAt x 139074=(q ^^ b,q) ∧
    run (flip (run x 69193) 220) 69881 5=(!(q ^^ b)) :=
  let h := verified q b
  ⟨onPair (initial q b),h.pick,(pairResult h).1,h.gate,(pairResult h).2,h.other⟩

theorem firstRoute (q : Bool) :
    let x := board q false
    let y := board q true
    ∃i j, 0≤i ∧ i<8 ∧ 166≤j ∧ j≤307 ∧
      Trail x y i 69106 j ∧
      Trail (run x 69106) (run y 69106) j 87 220 := by
  have a := verified q false
  have d := verified q true
  apply transport (common q false q true) (agree a.face d.face)
  intro c
  exact (by decide : false≠true) (a.pick.symm.trans (c.trans d.pick))


theorem laterRoute (b : Bool) :
    let x := board false b
    let y := board true (!b)
    ∃i j, 0≤i ∧ i<8 ∧ 166≤j ∧ j≤307 ∧
      Trail x y i 138643 j ∧
      Trail (run x 138643) (run y 138643) j 87 220 := by
  have a := verified false b
  have d := verified true (!b)
  apply second (common false b true (!b)) (agree a.edge d.edge)
  intro c
  exact (by decide : false≠true) (a.gate.symm.trans (c.trans d.gate))

end Rule30.Penta.Toll.EyeLatch
