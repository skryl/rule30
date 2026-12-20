import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestThreeCore

/-!
The updated counter controls a second operation on ray 1720.
One mode uses that cell as persistent storage, the other as
a combinational output of the same live digits.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Three
open Carrier (ray)
set_option maxRecDepth 30000
set_option maxHeartbeats 23000000

def body (b u q : Bool) := scan (core b u q) 4008

theorem check : ∀b u q,
    let p := body b u q
    196<p.1 ∧ p.2.testBit 196=u ∧
    (b=true → 1705<p.1 ∧ p.2.testBit 1705=(q == u)) ∧
    (b=false → p.1=1705 ∧ ∀e,
      1705<(scan (extend p e) 3).1 ∧
      (scan (extend p e) 3).2.testBit 1705=(e ^^ (q || u))) := by
  decide +kernel

variable {x : Row} {t : Nat} {b u q : Bool}

theorem At.response (h : At x t b u q) :
    let s := t+4008
    ray x s 211=u ∧
    (b=true → ray x s 1720=(q == u)) ∧
    (b=false → ray x (s+3) 1720=(ray x s 1720 ^^ (q || u))) := by
  have v : Known (ray x (t+4008)) (body b u q) := h.clock.run h.data 4008
  obtain ⟨a,c,g,d⟩ := check b u q
  refine ⟨(v 196 a).symm.trans c,?_,?_⟩
  · intro l
    exact (v 1705 (g l).1).symm.trans (g l).2
  intro l
  have m := v.extend
  rw [(d l).1,show (15:Int)+↑(1705:Nat)=1720 by decide] at m
  have w := (h.clock.later (k:=4008) (by decide)).run m 3
  obtain ⟨j,z⟩ := (d l).2 (ray x (t+4008) 1720)
  exact (w 1705 j).symm.trans z

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Three
