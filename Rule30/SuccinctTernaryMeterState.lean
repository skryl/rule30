import Rule30.SuccinctTernaryMeterFlow

/-!
The actual state of both registers on the infinite launch. At the
fixed frame of every record the physical counter comprises precisely
hits s j pulses, followed by the carry marker. The probe leading the
record reports positive versus zero without consuming the count.
-/
namespace Rule30.Succinct.Ternary
open RingScan
open ForwardLoom.Bobbin.Relay
open Rail.Profile.TwentyThree.ArrayBit.Parallel
open Field Field.Pair Field.Pair.Prime
open Rail.Profile.Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open SelectMap
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

namespace Meter
open Weight (State)

theorem transfer {x y : Tape} {n i : Nat} {a : Fin 5}
    (l : 2≤n) (e : State x n i a) (h : ∀j<n,x j=y j) : State y n i a := by
  have t := Race.Guard.agree l e.pulses.future h
  rw [Future,List.length_reverse,List.reverse_reverse,stack,train_size] at t
  exact ⟨t,⟨Race.Guard.agree l e.marker.future (Machine.Fixed.tickSame h _)⟩⟩

theorem beforeTest {s : Stream} {j : Nat} {x y : Tape}
    (h : Mark x 36 (pattern 2))
    (l : drop x 36=tape (blocks s j) (tape test y)) :
    State (steps x (12*cost j)) (36+195134*j) (hits s j) (state (incoming s j)) ∧
    steps x (12*cost j+192) (36+195134*j+265)=decide (0<hits s j) := by
  have p := arrival s j
  have a : State x 36 0 2 := ⟨rfl,h⟩
  have t := Weight.cross p (by decide) a l
  rw [Nat.zero_add] at t
  have r : State (steps x (12*cost j)) (36+195134*j) (hits s j) (state (incoming s j)) :=
    Weight.State.delay ⟨t.1,t.2⟩
  have d : drop (steps x (12*cost j)) (36+195134*j)=
      tape test (Rail.Profile.fillTrace (stack (cost j)) y) := by
    rw [Repeat.before,show Rail.Profile.trace _ _ _=stack (cost j) from (Distance.split t.1).1,
      p.after l,Weight.waiting]
  rw [steps_add _ (12*cost j) 192]
  exact ⟨r,Weight.probeField (by omega) r d⟩

theorem staged (s : Stream) (j : Nat) :
    let x := SelectMap.seed (blocks s (j+1))
    State (steps x (10+12*cost j)) (36+195134*j) (hits s j) (state (incoming s j)) ∧
    steps x (202+12*cost j) (36+195134*j+265)=decide (0<hits s j) := by
  obtain ⟨h,d⟩ := SelectMap.ready (blocks s (j+1))
  rw [blocks,group,tape_append,tape_append,tape_append] at d
  have z := beforeTest (s:=s) (j:=j) h d
  rw [←steps_add,←steps_add,
    show 12+12*cost j=2+(10+12*cost j) by omega,
    show 12+(12*cost j+192)=2+(202+12*cost j) by omega,
    steps_add _ 2,steps_add _ 2,←SelectMap.warm] at z
  exact z

theorem active (s : Stream) (j : Nat) :
    State (steps (source s) (10+137904*j)) (36+195134*j) (hits s j) (state (incoming s j)) := by
  have a := (staged s j).1
  rw [show 10+137904*j=10+12*cost j by unfold cost;omega]
  apply transfer (by omega) a
  apply Machine.Fixed.tickSame
  intro i h
  exact (full s (j+1) i (by omega)).symm

theorem report (s : Stream) (j : Nat) :
    Rule30.run (start s) (202+137904*j) (-99-57230*↑j)=decide (0<hits s j) := by
  have e := (Machine.Fixed.tickSame (full s (j+1)) (202+12*cost j)
    (36+195134*j+265) (by omega)).trans (staged s j).2
  rw [show 202+12*cost j=202+137904*j by unfold cost;omega,←run_eq] at e
  rw [show (-99:Int)-57230*↑j=↑(202+137904*j:Nat)-↑(36+195134*j+265:Nat) by omega]
  simpa only [start,atTime,Cascade.frame,Int.zero_add] using e

end Meter
end Rule30.Succinct.Ternary
