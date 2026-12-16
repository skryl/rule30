import Rule30.MovingReelShortMinimum

/-! Release the last return into permanent period-101 stock. -/
namespace Rule30.MovingReel
namespace Retry
namespace Finite
open CyclicScan HiddenTile HiddenTile.Holly.Home
open Two.Feedback.Control
open Routing.Op (LeftEq Pins preserve)
open ForwardLoom.Braid (view view_run)

def finishGo := Shuttle.Dual.rise.load (Holly.load spins (Nine.Launch Nine.low))
def finishLine :=
  Dense.load (Shuttle.Dual.device (MovingReel.table Retry.table)).tape (Shuttle.socket finishGo)
def finalUnit := collect finishLine

def controller : Nat → Row
  | 0 => finalUnit
  | k+1 => unit (controller k)

def Active (x : Row) (k : Nat) (i : Retry) := LeftEq x (controller k) ∧ i.readout.placed x
def Delivered (x : Row) (k : Nat) (i : Retry) :=
  Dispatch (view x 8) (controller k) i

variable {x : Row} {i : Retry} {k : Nat}

theorem Delivered.taken (h : Delivered x k i) : Active (run x 17) k i := by
  have a := (Dispatch.sent h).taken
  rw [show view x 8=Twin.after x 0 8 by rfl,Twin.combine,Twin.combine] at a
  have z : Twin.after x (0+(13+4)) (8+ (-6+ -2))=run x 17 := by
    funext j
    rw [Twin.after,view,show (8:Int)+ (-6+ -2)+j=j by omega]
  rw [z] at a;exact a

theorem Active.next (h : Active x (k+1) i) : Active (run x speed) k i.next :=
  (show Retry.Trip x (controller k) i from ⟨h.1,h.2⟩).returns

theorem Active.last (h : Active x k i) :
    Active (run x (speed*k)) 0 (phase i k) := by
  induction k generalizing x i with
  | zero => exact h
  | succ k ih =>
    have e (j : Nat) : phase i (j+1)=phase i.next j := by
      induction j with
      | zero => rfl
      | succ j z => rw [phase,z];rfl
    rw [e,Nat.mul_succ,Nat.add_comm,run_add]
    exact ih h.next

theorem Active.free (h : Active x 0 i) :
    Nine.Trigger (view (run x 1103) (-863))
      (departure (Retry.table i.readout.tally)) := by
  have g := (Register.collect (y:=finishLine) h.2 h.1).2
  have c := Shuttle.Dual.finish (f:=MovingReel.table Retry.table) (z:=i.readout.tally)
    (y:=Shuttle.socket finishGo) g
  have d := Shuttle.Dual.write (z:=MovingReel.table Retry.table i.readout.tally) (y:=finishGo) c
  rw [Twin.combine,Twin.combine] at d
  let w := Twin.after x 172 (-85)
  have a := Shuttle.Dual.Written.start (y:=Holly.load spins (Nine.Launch Nine.low))
      (x:=w) (z:=MovingReel.table Retry.table i.readout.tally) d
  have u := Holly.Held.step (a:=spins) (y:=Nine.Launch Nine.low) a
  have e : Recurrent.frame (Twin.after w 18 (-12)) (Holly.cost spins)=
      Twin.after (Twin.after w 18 (-12)) 26 (-12) := by
    funext j
    rw [Recurrent.frame,Twin.after,Twin.after,view,show Holly.cost spins=2 by rfl]
    congr 1 <;> omega
  rw [e,Twin.combine] at u
  unfold w at u
  rw [Twin.combine] at u
  have t := Nine.launch (y:=Nine.low) u
  rw [Nine.start,Twin.after,view_run,←run_add,show 172+44+887=1103 by decide] at t
  have z : Fir.view (view (run x 1103) (-85+ (-12+ -12))) (-754)=view (run x 1103) (-863) := by
    funext j
    rw [Fir.view,view,view];congr 1;omega
  rw [z] at t;exact t

end Finite
end Retry
end Rule30.MovingReel
