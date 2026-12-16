import Rule30.TrackDuetController

namespace Rule30.TrackDuet
open ForwardLoom.B75.Meter
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
set_option Elab.async false
set_option maxHeartbeats 450000
open ForwardLoom.Spur (heads)
open Queue (skip production)
open TrackChorus (A Heard)


variable {x : Row} {D : Dates} (h : Schedule D) (g : Ready x (slot 0))

include h in
theorem initial (t : Nat) (b : t<D 0) : ¬Fire D t := by
  rintro ⟨i,rfl⟩
  cases i with
  | zero => omega
  | succ i => exact Nat.not_lt.mpr (Nat.le_of_lt (ordered h (Nat.succ_pos i))) b

include h in
theorem between (k t : Nat) (w : D k<t) (b : t<D (k+1)) : ¬Fire D t := by
  rintro ⟨i,rfl⟩
  rcases Nat.lt_trichotomy i k with y|y|y
  · have := ordered h y;omega
  · rw [y] at w;omega
  by_cases e : i=k+1
  · rw [e] at b;omega
  have := ordered h (show k+1<i by omega);omega

include h in
theorem visits (x : Row) (k : Nat) : before x D (D k)=visit x D k := by
  induction k with
  | zero =>
    have e := stretch (s:=0) (n:=D 0) x (fun t _ b => initial h t (by omega))
    rw [Nat.zero_add,before] at e;exact e
  | succ k ih =>
    have a := h.later k
    have y : D k+distance D k=D (k+1) := by unfold distance;omega
    have e := leave x (s:=D k) ⟨k,rfl⟩ (h.spacing k).1
      (fun t l b => between h k t l (by omega))
    rw [y,ih] at e;exact e

include h g in
theorem single (k : Nat) :
    before x D (D k) (-3)=true ∧ setPin (before x D (D k)) true (-3)=false ∧
      ∀j : Int,j≠ -3 → setPin (before x D (D k)) true j=before x D (D k) j := by
  rw [visits h];exact h.single g k

include h g in
theorem compare (k : Nat) :
    hit (before x D (D (k+1)+1)) ↔ TrackClock.accepts (TrackClock.gap D k) := by
  rw [edit (show Fire D (D (k+1)) from ⟨_,rfl⟩),visits h]
  exact (h.compared g k).2

open HiddenTile hiding Ready
open HiddenTile.Holly HiddenTile.Holly.Home.Nine

theorem pin {m : Slot} (a : Ready x m) (b : Bool) :
    Rule30.step (setPin x b) (-2)= !b := by
  let z := batch (List.replicate 4 327684) (payload 0 (guide middle (last stock)))
  have e : inline x z (phase m) := a.installed
  have c : x (-1)=false := (lowWord e 18 (by decide)).symm
  have d : x (-2)=false := (lowWord e 17 (by decide)).symm
  change Rule30.localRule (!b) (x (-2)) (x (-1))= !b
  rw [c,d]
  cases b <;> decide

def monitor (f : Film) (t : Nat) := decide (blockTime∣t) && !f (t+1) (-2)

include h g in
theorem fired (t : Nat) : monitor (before x D) t=true ↔ Fire D t := by
  simp only [monitor,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  constructor
  · rintro ⟨y,b⟩
    by_cases l : Fire D t
    · exact l
    obtain ⟨m,a⟩ := ready h g y
    have v := pin a false
    rw [a.pins.2.1] at v
    rw [idle l,v] at b;contradiction
  intro l
  have y : blockTime∣t := by obtain ⟨k,rfl⟩ := l;exact h.aligned _
  obtain ⟨_,a⟩ := ready h g y
  rw [edit l,pin a]
  exact ⟨y,rfl⟩

end Rule30.TrackDuet
