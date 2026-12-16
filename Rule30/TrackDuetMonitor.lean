import Rule30.TrackDuetVisits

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

open TrackNeedle (First)
open TrackClock (gap accepts strobes)

variable {x : Row} {D : Dates} {k t : Nat} (h : Schedule D) (g : Ready x (slot 0))

include h g in
theorem start :
    First (fun t => monitor (before x D) t=true) 0 (D 0) :=
  ⟨Nat.zero_le _,(fired h g _).mpr ⟨0,rfl⟩,
    fun _ _ l v => initial h _ l ((fired h g _).mp v)⟩

include h g in
theorem next (k : Nat) :
    First (fun t => monitor (before x D) t=true) (D k+1) (D (k+1)) :=
  ⟨h.later k,(fired h g _).mpr ⟨_,rfl⟩,
    fun _ a l v => between h _ _ a l ((fired h g _).mp v)⟩

include h g in
theorem heard : Heard (monitor (before x D)) k t ↔ t=D k := by
  constructor
  · intro y
    induction y with
    | first v => exact v.unique (start h g)
    | @next k s t v y ih =>
      rw [ih] at y
      exact y.unique (next h g _)
  rintro rfl
  induction k with
  | zero => exact .first (start h g)
  | succ k ih => exact .next ih (next h g _)

/-- Count pulses indicated by site -2, then read the verdict at -1
    on the same tick. No dates or numerical gap calculations are inputs. -/
def Mark (f : Film) (k : Nat) :=
  ∃t,Heard (monitor f) (k+1) t ∧ f (t+1) (-1)=false

def Hit (f : Film) (k : Nat) := Mark f k ∧ Mark f (k+10) ∧ Mark f (k+20)

def Alarm (f : Film) := ∃k,Hit f k

include h g in
theorem mark (k : Nat) : Mark (before x D) k ↔ accepts (gap D k) := by
  rw [←compare h g k]
  have a := (fired h g (D (k+1))).mpr ⟨_,rfl⟩
  simp only [monitor,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at a
  simp only [Mark,heard h g,exists_eq_left,hit,a.2,true_and]

include h g in
theorem lock (k : Nat) : Hit (before x D) k ↔ TrackClock.hit D k := by
  simp only [Hit,mark h g,TrackClock.hit]

theorem equivalent {P : CTS.Program} {u : Word} (l : line P u k≠[]) :
    accepts (gap (plan P u) k) ↔ accepts (gap (strobes P u) k) := by
  rw [TrackClock.gap,plan,plan,TrackChorus.advance l,Nat.mul_add,Nat.add_sub_cancel_left,
    show scale=2^22 by decide,TrackClock.scaled,
    TrackClock.launchGap l,TrackClock.panelScale,TrackClock.wait]
  change accepts (TrackChorus.move P u k) ↔ accepts (TrackChorus.move P u k+21*2^(3*k))
  unfold TrackClock.accepts;omega

end Rule30.TrackDuet
