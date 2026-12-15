import Rule30.WatchHeadCanalChimeLeadResult

/-! The limitation of this particular inverse installation.
Throughout preparation every individual phase-four receiver
sample is the same idle field, although each site-four input
remains causally able to trip the oscillator. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Lead
open Watched.Control.Seven.Edge
open Sound

theorem idle (xs : List Letter) (a : Bool) (j : Nat) (l : Port.test j≤stage xs) :
    let y := run (physical xs a) (Port.test j)
    (y 4,y 5,y 6,y 7,y 8)=(true,true,true,true,false) := by
  have h := rear (stage xs) a
  have b : Lower (run (run (physical xs a) (Port.test j)) (stage xs-Port.test j))
      (Latch.origin (stage xs) 0) 8 := by
    rw [←run_add,Nat.add_sub_cancel' l]
    exact h
  have c := Fork.westward (Latch.west b) (Port.test j+4)
  rw [show Latch.origin (stage xs) 0-41*↑(stage xs-Port.test j:Nat)-
      41*↑(Port.test j+4:Nat)=41 by unfold Latch.origin Latch.distance site;omega] at c
  have d := c.phase (u:=3) (by unfold Port.test;omega)
  dsimp only
  rw [show (4:Int)=41-↑(37:Nat) by omega,d,
      show (5:Int)=41-↑(36:Nat) by omega,d,
      show (6:Int)=41-↑(35:Nat) by omega,d,
      show (7:Int)=41-↑(34:Nat) by omega,d,
      show (8:Int)=41-↑(33:Nat) by omega,d]
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Lead
