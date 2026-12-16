import Rule30.CompassQueueFlareDriftGridBoth

/-! Which cells can send on each source input. A short mark writes two requests, one for each changed source bit. Only the earlier one reaches the reader. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Bell.Crest.Scan.Relay (Contact)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {b : Bool}

open Scan (aphase zeros pairs turn turn_even turn_step pairs_end zeros_end spin Next high_one high_zero source)
open Duet (Cfg)
variable {w : Word} {k : Nat}

theorem below (h : slot (strip w) k=true) :
    knob w k=true ∧ k<7*Scan.width w+7 := by
  by_cases l : k<(strip w).length
  · rw [slot,List.getElem?_eq_getElem l] at h
    simp only [strip,List.getElem_ofFn,Option.getD] at h
    rw [strip,List.length_ofFn] at l
    exact ⟨h,l⟩
  rw [slot,List.getElem?_eq_none (Nat.le_of_not_gt l)] at h
  contradiction

theorem active (l : i≤m) :
    slot (strip (variant m i b)) k=true ↔
      (b=false ∧ k=span m i) ∨ k=Scan.span m i := by
  constructor
  · intro h
    have c := (below h).1
    rw [knob,width l] at c
    split at c
    next g =>
      rw [(contacts m i b _).2] at c
      split at c
      next e => exact .inl ⟨by cases b <;> simp_all,by unfold span;omega⟩
      contradiction
    split at c
    next f =>
      rw [(contacts m i b _).1,decide_eq_true_eq] at c
      exact .inr (by unfold Scan.span;omega)
    contradiction
  have g : i≤Scan.width (variant m i b) := by rw [width l];exact l
  rintro (⟨rfl,rfl⟩|rfl)
  · have a := shortPin g
    rw [width l,(contacts m i false _).2,if_pos rfl] at a
    exact a
  have a := longPin g
  rw [width l,(contacts m i b _).1,decide_eq_true rfl] at a
  exact a

theorem release (l : i≤m) (b : Bool) :
    drive (both.row (variant m i b)) (limit m i b) := by
  rw [row]
  apply sender
  constructor
  · rw [active l,limit];cases b <;> simp
  intro k h
  cases c : slot (strip (variant m i b)) k
  · rfl
  rw [active l] at c
  unfold limit at h
  cases b <;> simp [span,Scan.span] at h c <;> omega

theorem idle (m : Nat) : both.row (pairs (m+1))=bare := by
  rw [row]
  apply quiet
  intro k
  cases c : slot (strip (pairs (m+1))) k
  · rfl
  have z := (below c).1
  simp [knob,ordinary,Scan.plain] at z

theorem distinct {a : Bool} :
    limit m i a=limit m j b ↔ i=j ∧ a=b := by
  cases a <;> cases b <;> simp [limit,span,Scan.span] <;> omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
