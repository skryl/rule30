import Rule30.TrackSpoolSpindlePortalShadeHalfRun

/-!
A receiver collapses an arbitrary incoming count to three cases.
At one fixed time its outgoing trit is hot on zero, cold on one
and warm on every larger count. The next five trits are also fixed
by the case. The cells beyond the receiver can be set independently.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
namespace Junction
variable {x s : Tape} {n i j k : Nat} {a b c : Bool}

def plate : Nat := 0x4eb3a96d38
def pre := digits "2202021201212212121212121222212001212"
def tag : Nat → Trace
  | 0 => digits "201212"
  | 1 => digits "020212"
  | _+2 => digits "122021"
def feed (s : Tape) := Rec.concat plate.testBit 39 (Repeat.unscan pre.reverse s)
def three : Nat → Carry
  | 0 => hot
  | 1 => cold
  | _+2 => warm

theorem none : examine 37 plate [] (mark false) (pre++tag 0)=true := by decide +kernel
theorem single : examine 37 plate [] (clock++mark true) (pre++tag 1)=true :=
  by decide +kernel
theorem plural : examine 37 plate [] (clock++clock) (pre++tag 2)=true := by decide +kernel

theorem send (l : 2≤n) (h : Future x n (signal i (phase false i)))
    (w : Window x n 39 plate.testBit) :
    Future x (n+39) (pre++tag i) := by
  match i with
  | 0 =>
    have z : examine 37 plate (trace x n 4) (mark false) (pre++tag 0)=true := by
      rw [←none];rfl
    exact examine_ok l w rfl h z
  | 1 =>
    have z : examine 37 plate (trace x n 4) (clock++mark true) (pre++tag 1)=true := by
      rw [←single];rfl
    exact examine_ok l w rfl h z
  | i+2 =>
    have z : examine 37 plate (trace x n 4) (clock++clock) (pre++tag 2)=true := by
      rw [←plural];rfl
    have p : Future x n (many clock (i+2)++mark (phase false (i+2))) := h
    rw [more,more,List.append_assoc,List.append_assoc,
      ←List.append_assoc clock clock] at p
    exact examine_ok l w rfl (taken p rfl).1 z

theorem presents (l : 2≤n) (h : Future x n (signal i (phase false i)))
    (w : drop x n=feed s) :
    Future (steps x 37) (n+39) (tag i) ∧ drop (steps x 37) (n+39)=s := by
  obtain ⟨p,t⟩ := Stage.unpack w
  obtain ⟨r,g⟩ := taken (send l h p) (show pre.length=37 by rfl)
  have e : trace (steps x 37) (n+39) 37=pre.reverse := r
  exact ⟨g,by rw [Repeat.before,e,t,Repeat.packed]⟩

theorem exposed (l : 2≤n) (h : Future x n (signal i (phase false i)))
    (w : drop x n=feed s) :
    state (push (steps x 37)) (n+39)=three i := by
  have e := (presents l h w).1
  match i with
  | 0 => exact (future_cons.mp e).1
  | 1 => exact (future_cons.mp e).1
  | _+2 => exact (future_cons.mp e).1

end Junction
end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
