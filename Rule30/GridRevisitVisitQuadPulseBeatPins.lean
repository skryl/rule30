import Rule30.GridRevisitVisitQuadPulseBeatClock

/-!
A literal binary counter read on every visit. At exhaustion the low bit controls a flip of the middle digit. The zero test and the low bit can each be replaced at tick 13.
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

namespace Quad.Pulse.Beat.Divider
open Twin.Stage

structure Pins (x : Tape) (n : Nat) (v a b c : Bool) : Prop where
  guide : x (n+11)=true
  zero : x (n+12)=v
  blank : x (n+13)=false
  low : x (n+14)=a
  one : x (n+15)=true
  middle : x (n+16)=b
  high : steps x 2 (n+60)=c

variable {x : Tape} {n i j : Nat} {v a b c : Bool}

private theorem table : ∀q : Fin 8, ∀h : Bool,
    let m := computed (prior h) 13 (phase q)
    let u := Repeat.manyBits (List.replicate 15 cold) (phase q >>> 30)
    m.testBit 11=true ∧ m.testBit 12=h ∧ m.testBit 13=false ∧
    m.testBit 14=q.val.testBit 0 ∧ m.testBit 15=true ∧ m.testBit 16=q.val.testBit 1 ∧
    u.testBit 30=q.val.testBit 2 := by decide +kernel

theorem pins (h : Running x n i false) (g : Holds x n j) :
    Pins (steps x 13) n (i==0) ((j%8).testBit 0) ((j%8).testBit 1) ((j%8).testBit 2) := by
  have f : Future x n (prior (i==0)) := by
    cases i with
    | zero => exact h.mark.future
    | succ i =>
      rw [Nat.add_comm] at h
      exact h.pulses.split.1.future
  have q : Low (drop x n) (phase (index j)) := fun r l => g r (by omega)
  have d : 11≤(prior (i==0)).length ∧ (prior (i==0)).length≤13 := by
    cases (i==0) <;> decide
  have w : Low (drop x (n+30)) (phase (index j) >>> 30) := by
    intro r l;rw [drop,Nat.add_assoc,g _ (by omega),Nat.testBit_shiftRight]
  obtain ⟨m,r,t,y,z,p,u⟩ := table (index j) (i==0)
  refine ⟨(known f q d.2 11 (by omega) (by decide)).trans m,
    (known f q d.2 12 (by omega) (by decide)).trans r,
    (known f q d.2 13 (by omega) (by decide)).trans t,
    (known f q d.2 14 (by omega) (by decide)).trans y,
    (known f q d.2 15 (by omega) (by decide)).trans z,
    (known f q d.2 16 (by omega) (by decide)).trans p,?_⟩
  rw [←steps_add]
  exact (extrapolate w 15 30 (by decide) (by decide)).trans u

theorem Ready.pins (h : Ready x n i) (l : j≤i) :
    Pins (steps x (96*j+13)) n (j==i) ((j%8).testBit 0) ((j%8).testBit 1) ((j%8).testBit 2) := by
  obtain ⟨f,g⟩ := h.atIndex l
  rw [steps_add,show (j==i)=(8*(i-j)==0) by apply Bool.eq_iff_iff.mpr;rw [beq_iff_eq,beq_iff_eq];omega]
  exact Divider.pins f g

def Value (x : Tape) (n : Nat) (a b c : Bool) :=
  x (n+15)=a ∧ x (n+16)=b ∧ x (n+60)=c

theorem Pins.project (q : Pins x n v a b c) :
    Value (steps x 2) n a (b ^^ (v && a)) c := by
  refine ⟨?_,?_,q.high⟩ <;>
    simp only [steps,push,q.guide,q.zero,q.blank,q.low,q.one,q.middle] <;>
    cases v <;> cases a <;> cases b <;> rfl

private theorem high_stable (k : Nat) (l : k<56) (z : Bool) :
    steps (RingScan.replace x (n+k) z) 2 (n+60)=steps x 2 (n+60) := by
  simp (disch := omega) only [steps,push,RingScan.replace,if_neg]

theorem Pins.flag (q : Pins x n v a b c) (z : Bool) :
    Pins (RingScan.replace x (n+12) z) n z a b c := by
  refine ⟨?_,?_,?_,?_,?_,?_,(high_stable _ (by decide) z).trans q.high⟩ <;>
    simp [RingScan.replace,q.guide,q.zero,q.blank,q.low,q.one,q.middle]

theorem Pins.data (q : Pins x n v a b c) (z : Bool) :
    Pins (RingScan.replace x (n+14) z) n v z b c := by
  refine ⟨?_,?_,?_,?_,?_,?_,(high_stable _ (by decide) z).trans q.high⟩ <;>
    simp [RingScan.replace,q.guide,q.zero,q.blank,q.low,q.one,q.middle]

theorem Ready.value (h : Ready x n i) (l : j≤i) :
    Value (steps x (96*j+15)) n ((j%8).testBit 0)
      ((j%8).testBit 1 ^^ ((j==i) && (j%8).testBit 0)) ((j%8).testBit 2) := by
  rw [show 96*j+15=96*j+13+2 by omega,steps_add]
  exact (h.pins l).project

end Quad.Pulse.Beat.Divider

end Rule30.Grid.Revisit.Visit
