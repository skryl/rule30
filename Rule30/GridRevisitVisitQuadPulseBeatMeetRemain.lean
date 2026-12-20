import Rule30.GridRevisitVisitQuadPulseBeatMeetContact

/-!
While the front has k turns remaining, every western cell feels exactly k full turns of the ordinary Q drive. This is an equality of entire tapes, including any live data stored far beyond the contact.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat.Toggle.Meet
open Three (East western)
open Ruler (frame)
open Field.Machine (Fixed.supply Fixed.start)
open Twin.Stage

def Remain (x : Row) (r h : Nat) := Shows x r ((stack (8*h)).reverse++fence)

variable {x y : Row} {r h k : Nat}

theorem expand (k h : Nat) :
    (stack (8*(k+h))).reverse++fence=
    (stack (8*k)).reverse++((stack (8*h)).reverse++fence) := by
  rw [stack,stack,stack,Nat.mul_add,Nat.add_comm (8*k),append_train,List.reverse_append,
    List.append_assoc]

theorem Remain.advance (a : Remain x r (k+h)) : Remain (frame x (96*k)) r h := by
  rw [Remain,expand] at a
  have q := skip a
  rw [List.length_reverse,stack,train_size,show 12*(8*k)=96*k by omega] at q
  exact q

theorem Remain.input (a : Remain x r h) : Shows x r (trigger (decide (0<h))) := by
  cases h with
  | zero => exact a
  | succ h =>
    rw [Remain,Nat.add_comm h,expand] at a
    have p := take a
    rw [show (stack (8*1)).reverse=trigger true++(stack (8*1)).reverse.drop 26 by rfl] at p
    rw [decide_eq_true (show 0<h+1 by omega)]
    exact take p

theorem Remain.supply (a : Remain x r (k+h)) (e : East x 4) (hr : 2≤r) :
    drop (western (frame x (96*k))) r=fillTrace (stack (8*k)) (drop (western x) r) := by
  rw [Remain,expand] at a
  obtain ⟨q,p⟩ := Fixed.start (3*k+1) false (western x)
  have f := collect e q.pulses p (take a) hr (by
    rw [List.length_reverse,stack,train_size];omega)
  rw [Future,List.length_reverse,List.reverse_reverse,stack,train_size,
    show 12*(8*k)=96*k by omega] at f
  have eq := shadow e q.pulses p (t:=96*k) (by omega)
  rw [←eq,←Rec.split,Repeat.before,f,Rec.split,p];rfl

theorem Remain.drive (a : Remain x r (k+h)) (e : East x 4) (hr : 2≤r)
    (g : East y 4) (u : drop (western x) r=western y) :
    drop (western (frame x (96*k))) r=western (frame y (96*k)) := by
  rw [a.supply e hr,u,show 96*k=12*(8*k) by omega,clock g]

end Quad.Pulse.Beat.Toggle.Meet

end Rule30.Grid.Revisit.Visit
