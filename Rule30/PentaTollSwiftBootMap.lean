import Rule30.PentaTollSwiftBootEast
import Rule30.PentaTollSwiftBootCycleResult

/-! The alternating three-slot sender and three-slot reset have
the exact same western half-row at every pickup. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Cycle
open Attach (East Closed)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 400000

theorem arm (u : East) : Armed (Attach.board (supply cards menu 0) false u) := by
  rw [Armed,show Attach.board (supply cards menu 0) false u 220=u 0 by rfl]
  exact Attach.arm cards menu rfl false u

theorem closed : Closed (supply cards menu 0) 834444 := by
  apply Attach.all
  intro u
  have t : supply cards menu (5+1)=supply cards menu 0 := periodic 0 1
  have r (b : Bool) : (cards 5).next (false,b)=false := by cases b <;> rfl
  exact Attach.closes (live (arm u) 5) (by rfl) t (r _) (by decide)

theorem western (b c : Bool) (w v : List Bool) (n m : Nat) (i : Int) (l : i<220) :
    run (rig.row (b::w)) (834444*n) i=run (rig.row (c::v)) (834444*m) i := by
  have h := closed.repeat (Attach.input b w) (Attach.input c v) n m i l
  rw [Attach.encode,Attach.encode] at h
  have eq (a : Bool) (s : List Bool) : row a s=Attach.row (supply cards menu 0) a s := rfl
  rw [installed,installed,eq,eq]
  exact h

end Rule30.Penta.Toll.Swift.Hold.Boot.Cycle
