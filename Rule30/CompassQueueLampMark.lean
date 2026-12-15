import Rule30.CompassQueueLampClock
import Rule30.CompassQueueMark

/-! At a genuine Queue launch a single raw cell distinguishes a one
from both zero and empty at the same relative offset. Its latch
reads a marked command on a prescribed congruence class of captures.
A right-support bound quantifies this installation's deadline. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Lamp
open Pulse (Word)
open Plan (Target)
open Quad.Glider.Lamp (seen flash)

theorem head (q : Panel) (j : Nat) (w : Word) :
    q.stream (launch j w+skip j false) (q.tap (j+1))=true ↔ w.head?=some true := by
  cases w with
  | nil =>
    rw [Panel.ends]
    have b := ((q.blank _ _).mp (q.touched (j+2) []).1).2
    have c := q.geometry (j+1)
    have h := b (q.tap (j+1)) (q.decreasing (by omega)) (by omega)
    rw [Panel.deck,vacant] at h
    simp [h]
  | cons b w =>
    cases b
    · rw [pop]
      have h := (q.nextRay j w).1
      rw [Panel.deck] at h
      simp [h]
    have h := (q.nextRay j w).1
    rw [Panel.deck] at h
    rw [show launch j (true::w)+skip j false=launch (j+3) w+2^(j+1) by
      rw [←pop j true w,skip,skip];simp [Nat.add_assoc],
      Bool.eq_not_of_ne (q.cell _ (j+1)).1,h]
    simp

theorem sampled (q : Panel) (E u j l : Nat) (w : Word)
    (h : E+u=launch j w+skip j false+2^(j+2)*l) :
    seen (mount q E (j+1) u) ↔ w.head?=some true := by
  rw [detects,h,q.periodic _ _ _ _ (q.decreasing (by omega))]
  exact head ..

theorem selected (p : Target) (E u j l : Nat) (c : CTS.Config p.prog)
    (a : c.phase=p.mark)
    (h : E+u=launch j c.tape+skip j false+2^(j+2)*l) :
    seen (mount (panel p.prog) E (j+1) u) ↔ p.marked c := by
  rw [sampled _ _ _ _ _ _ h,Target.marked,and_iff_right a]

theorem first (q : Panel) (E u j l : Nat) (w : Word)
    (h : E+u=launch j w+skip j false+2^(j+2)*l) (t : Nat) :
    flash (mount q E (j+1) u) t ↔
      arrival (q.P*u) (count (q.P*u))≤t ∧
      (t-arrival (q.P*u) (count (q.P*u)))%17=1 ∧ w.head?=some true := by
  rw [reports,←detects, sampled _ _ _ _ _ _ h]

theorem deadline {x : Row} {d m : Nat} {z : Int} (upper : ∀ i≥z,x i=false)
    (a : Armed x d m) : 17*↑d+917<z := by
  have e := a.contact.pad 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at e
  have f : run x d (base m)=true := e.symm
  have r := a.room
  apply Int.lt_of_not_ge
  intro b
  have w : run x d (base m)=run (fun _ => false) d (base m) :=
    light_cone (fun k lo _ => upper k (by unfold base at lo;omega))
  have dark (t : Nat) (i : Int) : run (fun _ => false) t i=false := by
    induction t generalizing i with
    | zero => rfl
    | succ t ih => rw [run,Rule30.step,ih,ih,ih];rfl
  rw [w,dark] at f
  contradiction

end Rule30.Rotor.Front.Pair.Compass.Queue.Lamp
