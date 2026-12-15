import Rule30.TwoSixValveJointPeriod

/-!
A stationary, four-site detector and a `Two.Realizes` proof.
The same program, input format and detector work for every
pair of natural counters. No adaptation or external occurrence
counters are needed for the detector.
-/
namespace Rule30.Two.Six.Valve.Rotor.Joint
open Ruler (frame)

def View (c : Ray.State 5) (r : Row) :=
  ∃ x y n, Running x y n ∧ c=state x y n ∧ r=run (source x y) (whenAt x y n)

variable {c : Ray.State 5} {r : Row} {x y n t : Nat}

theorem pulse (x y t : Nat) :
    detector.fires (run (source x y) t) ↔ 0<x ∧ y=0 ∧ t=11 := by
  rw [(front x y).pulse]
  simp [positive]

theorem independent (x y : Nat) (a b : Bool) (t : Nat) :
    detector.fires (trial (encoder.row (input x y)) a b t) ↔ a=false ∧ b=false ∧ t=11 := by
  rw [physical,(front x y).edit]

theorem gate (x y : Nat) (a b : Bool) :
    trial (encoder.row (input x y)) a b 11 8=(!(a || b)) := by
  rw [physical,(front x y).gate]

theorem operands (x y : Nat) :
    let r := run (encoder.row (input x y)) 10
    r 7=true ∧ r 8=(!positive x) ∧ r 9=positive y := by
  rw [physical]
  exact (front x y).controls

theorem exact (x y t : Nat) :
    detector.fires (run (encoder.row (input x y)) t) ↔ 0<x ∧ y=0 ∧ t=11 := by
  rw [physical,pulse]

theorem quiet (g : Running x y n) (l : t<whenAt x y n) :
    ¬detector.fires (run (source x y) t) := by
  intro f
  obtain ⟨p,q,rfl⟩ := (pulse x y _).mp f
  have k := g.resolve_left (by unfold Live;omega)
  unfold whenAt date tick phase at l
  rw [show n/4=0 by omega,Nat.mul_zero] at l
  repeat' first | omega | split at l

theorem View.read (v : View c r) :
    ∃ t p, Checkpoint p ∧ Shows (fun j => r (j+(t:Nat))) p c := by
  obtain ⟨x,y,n,h,rfl,rfl⟩ := v
  exact ⟨_,_,(current h).1,snapshot h⟩

theorem View.finish (v : View c r) (h : Two.stopped program c) : detector.fires r := by
  obtain ⟨x,y,n,g,rfl,rfl⟩ := v
  have l : ¬Live x y := fun a => live a n h
  have u := g.resolve_left l
  have q : n=0 ∨ n=1 ∨ n=2 := by omega
  rcases q with rfl|rfl|rfl
  · exact False.elim ((by decide : Instr.decX (1 : Fin 6) 2≠.halt) h)
  · rw [state,iterateSource,testX,iterateSource] at h
    cases x <;> simp [Two.stopped,first,program,positive] at h
  rw [pulse]
  unfold Live at l
  exact ⟨by omega,by omega,by simp [whenAt,date,tick,phase]⟩

theorem View.advance (v : View c r) (a : ¬ Two.stopped program c) :
    ∃ k, 0<k ∧ View (Two.step program c) (run r k) ∧
      ∀ j<k, ¬detector.fires (run r j) := by
  obtain ⟨x,y,n,g,rfl,rfl⟩ := v
  let k := whenAt x y (n+1)-whenAt x y n
  have l : whenAt x y n<whenAt x y (n+1) := later ..
  have e := next g a
  refine ⟨k,by unfold k;omega,?_,?_⟩
  · refine ⟨x,y,n+1,e,(Log.next_step ..).symm,?_⟩
    rw [←run_add,show whenAt x y n+k=whenAt x y (n+1) by unfold k;omega]
  intro j q
  rw [←run_add]
  exact quiet e (by unfold k at q;omega)

def simulation : Two.Realizes program detector where
  Rel := View
  finish h g := ⟨0,h.finish g⟩
  advance v a := v.advance a

theorem init (x y : Nat) : simulation.Rel (start x y) (encoder.row (input x y)) := by
  rw [physical]
  exact ⟨x,y,0,Or.inr (by decide),rfl,rfl⟩

theorem correct (x y : Nat) : Halts (Two.step program) (Two.stopped program) (start x y) ↔
    detector.eventually (encoder.row (input x y)) := simulation.correct (init x y)

end Rule30.Two.Six.Valve.Rotor.Joint
