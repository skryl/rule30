import Rule30.CompassBellGate

/-!
Popping is independent of both the program and the header.
At a nonempty launch the lowest active tap gives the address.
The next block clears for the first time at the suffix launch.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Bell
open Pulse (Word)
open Plan (Target)
open HeadPilot (q live)
open Span (covers width position)

variable (p : Target) (z j : Nat) (b : Bool) (w : Word)

theorem empty : row p z j w 2=w.isEmpty := by
  rw [(display ..).1]
  cases w <;> rfl

theorem head : row p z j (b::w) 15=b := by
  rw [(display ..).2.2.1]
  cases b <;> rfl

theorem touch : q.touch (row p z j w) (6*j) := by
  rw [row,Queue.Panel.touch,Ring.reset,Ring.lower _ _ (Ring.left _),launch,unit]
  refine ⟨Nat.dvd_mul_right ..,?_⟩
  rw [q.active]
  have := (shape p z j w).2
  exact decide_eq_true (by omega)

theorem clearance :
    q.First (row p z j (b::w)) (q.clear (6*(j+1))) (skip p j b w) := by
  obtain ⟨a,u⟩ := range p j b w
  apply Ring.clearance a (Nat.le_of_lt u)
  rw [endpoint,launch,unit]
  exact Nat.dvd_mul_right ..

def pop (x : Row) (j : Nat) :=
  Odometer.first (fun i => q.clear (6*(j+1)) (q.after x (i+1))) (unit (j+1))+1

theorem popped : pop (row p z j (b::w)) j=skip p j b w := by
  obtain ⟨a,u⟩ := range p j b w
  have g := clearance p z j b w
  rw [pop,Tally.found (k:=skip p j b w-1) (by omega)]
  · omega
  · dsimp only;rw [Nat.sub_add_cancel a];exact g.2.1
  intro i hi
  exact g.2.2 (i+1) (by omega) (by omega)

theorem measure {B : Nat} (h : covers (row p z j w) B) :
    width (row p z j w) B=64*launch p z j w := by
  apply Span.measure h
  rw [show -(↑(64*launch p z j w:Nat):Int)-2= -2*↑(32*launch p z j w+1:Nat) by omega]
  exact Beam.edge _

theorem address {B : Nat} (h : covers (row p z j w) B) :
    position (width (row p z j w) B) 32=6*j := by
  rw [position,measure p z j w h,show 2*32=64 from rfl,Nat.mul_div_cancel_left _ (by decide)]
  have f := shape p z j w
  have e := Nat.mul_pos (positive j) (Nat.succ_pos (body p z j w))
  apply Eq.symm
  apply (Turn.address (k:=body p z j w/2) _).1
  rw [launch,Nat.sub_add_cancel e,show 2*(body p z j w/2)=body p z j w by omega]
  rfl

theorem content {B : Nat} (h : covers (row p z j w) B) :
    Span.content (width (row p z j w) B) 32=body p z j w := by
  rw [Span.content,address p z j w h,measure p z j w h,show 2*32=64 from rfl,
    Nat.mul_div_cancel_left _ (by decide),launch,unit,Nat.mul_div_cancel_left _
    (Nat.two_pow_pos _),Nat.add_sub_cancel]

end Rule30.Rotor.Front.Pair.Compass.Bell
