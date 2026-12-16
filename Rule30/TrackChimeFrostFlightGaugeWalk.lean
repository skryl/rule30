import Rule30.TrackChimeFrostFlightGaugeDelay

/-! The external walk starts four ticks after the startup change.
Every following arm comes from return comparisons. The only
repetition counts are fixed constants of the finite cyclic table. -/
namespace Rule30.TrackChime.Frost.Flight.Gauge
open HiddenTile.Ivy.Fifo (Word)
open Ribbon (cell row edge Wake)
open HiddenTile.Ivy.Fifo (line cursor)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false
set_option maxHeartbeats 500000

inductive Armed (P : CTS.Program) (x : Row) (e : Int) : Nat → Nat → Prop
  | start {B} : Center.Edge x e → Wake x B → Armed P x e 0 (B+4)
  | step {i s b t} : Armed P x e i s →
      Dispatch x e i s b (Snap.pack (Point.slot P i b)) t → Armed P x e (i+1) t

def launch (P : CTS.Program) (w : Word) (i : Nat) := Arm w i (Online.start P w i)

theorem zero (P : CTS.Program) (w : Word) : launch P w 0=age w+4 := by
  rw [launch,Arm,Online.start,immediate];rfl

theorem rearm (P : CTS.Program) (w : Word) (i t : Nat) (b : Bool) :
    Dispatch (Ribbon.row w) (Ribbon.edge w) i (launch P w i) b (Snap.pack (Point.slot P i b)) t ↔
      (line P w i).head?=some b ∧ t=launch P w (i+1) := by
  have g := Online.atStart P w i
  have h (l : (line P w i).head?=some b) :
      Dispatch (Ribbon.row w) (Ribbon.edge w) i (launch P w i) b (Snap.pack (Point.slot P i b)) t ↔
        t=launch P w (i+1) := by
    have e := Point.selected P w i l
    obtain ⟨d,u,v⟩ := List.exists_cons_of_ne_nil
      (show line P w i≠[] by intro z;rw [z] at l;contradiction)
    rw [v,List.head?_cons] at l
    cases l
    rw [v] at g
    rw [launch,dispatch g,launch,e,Flight.spacing,v]
    rfl
  constructor
  · intro z
    have d := z
    obtain ⟨_,_,_,_,y,u,_⟩ := d
    have v := (date g y).2.symm.trans u
    exact ⟨v,(h v).mp z⟩
  rintro ⟨l,y⟩
  exact (h l).mpr y

variable {P : CTS.Program} {w : Word} {e : Int} {i t : Nat}

theorem sound (g : Armed P (Ribbon.row w) e i t) :
    e=Ribbon.edge w ∧ Online.Good P w i ∧ t=launch P w i := by
  induction g with
  | start a h =>
    rw [(Ribbon.awake ..).mp h,zero]
    exact ⟨Ribbon.marker a,Online.initial _ _,rfl⟩
  | step _ d ih =>
    obtain ⟨l,m,n⟩ := ih
    rw [l,n] at d
    obtain ⟨h,y⟩ := (rearm ..).mp d
    exact ⟨l,Online.advance _ _ _ m (by intro a;rw [a] at h;contradiction),y⟩

theorem available (g : Online.Good P w i) :
    Armed P (Ribbon.row w) (Ribbon.edge w) i (launch P w i) := by
  have visit (j : Nat) (l : j≤i) : Armed P (Ribbon.row w) (Ribbon.edge w) j (launch P w j) := by
    induction j with
    | zero =>
      rw [zero]
      exact .start (Ribbon.bounded _).1 ((Ribbon.awake ..).mpr rfl)
    | succ j ih =>
      obtain ⟨d,u,h⟩ := List.exists_cons_of_ne_nil (Online.live _ _ _ g j l)
      exact .step (ih (by omega)) ((rearm _ _ _ _ d).mpr ⟨by rw [h];rfl,rfl⟩)
  exact visit i (Nat.le_refl _)

end Rule30.TrackChime.Frost.Flight.Gauge
