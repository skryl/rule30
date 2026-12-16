import Rule30.CopperLoomClock

/-! The earlier station exposes a real AND at tick ten. One diagnostic flip there inverts the entire stationary outcome. -/
namespace Rule30.Copper.Loom
open Rotor.Front.Pair.Compass hiding bit base clock
open Queue.Flare
open Queue.Flare.Drift.Meet (station)
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (base trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit deadline)
open Packet (Has evolve)
open ForwardLoom.Bobbin.Fifo
open Center.Reverse (word)
set_option Elab.async false

variable {x : Row} {k m : Nat}

/-- All unequal operands, including arbitrarily distant later operands, are
blocked forever. The chosen station is part of the proof, not the receiver. -/
theorem decision (h : inputs x k m) (l : 0<k) (r : 0<m) :
    (run x 10 (contact (min k m))=decide (k=m)) ∧
    (k=m → Hit (trace x 2) (deadline k) ∧ Quiet (column x k true)) ∧
    (k≠m → Quiet (trace x 2) ∧ Hit (column x (min k m) true) (deadline (min k m))) := by
  have a := prepare h
  have b : 0<min k m := by omega
  have d : (decide (k≤m) || decide (m≤k))=true := by simp;omega
  have e : (decide (k≤m) && decide (m≤k))=decide (k=m) := by
    apply Bool.eq_iff_iff.mpr;simp;omega
  refine ⟨a.raw.trans e,?_,?_⟩
  · intro g
    have u := a.on b d (c:=false) (by rw [output,e,decide_eq_true g];rfl)
    have v := a.off b d (c:=true) (by rw [output,e,decide_eq_true g];rfl)
    rw [direct] at u
    rw [show min k m=k by omega] at u v
    exact ⟨u,v⟩
  intro g
  have u := a.off b d (c:=false) (by rw [output,e,decide_eq_false g];rfl)
  have v := a.on b d (c:=true) (by rw [output,e,decide_eq_false g];rfl)
  rw [direct] at u
  exact ⟨u,v⟩

theorem correct (h : inputs x k m) (l : 0<k) (r : 0<m) :
    (k=m ↔ fires x) ∧ (k=m → Hit (trace x 2) (deadline k)) ∧
    (k≠m → Quiet (trace x 2)) := by
  obtain ⟨_,p,q⟩ := decision h l r
  refine ⟨⟨fun e => ⟨_,(p e).1.first.1⟩,?_⟩,fun e => (p e).1,fun e => (q e).1⟩
  rintro ⟨t,z⟩
  exact Classical.byContradiction (fun g => (q g).1.absent t z)

theorem causal (h : inputs x k m) (l : 0<k) (r : 0<m) :
    let b := min k m
    (run x 10 (contact b)=true ↔ fires x) ∧
    ((∃t,double (column x b true) t) ↔ ¬fires x) := by
  have z := decision h l r
  dsimp only
  rw [z.1,decide_eq_true_eq,←(correct h l r).1]
  refine ⟨Iff.rfl,?_,fun g => ⟨_,(z.2.2 g).2.first.1⟩⟩
  rintro ⟨t,e⟩ g
  rw [show min k m=k by omega] at e
  exact (z.2.1 g).2.absent t e

end Rule30.Copper.Loom
