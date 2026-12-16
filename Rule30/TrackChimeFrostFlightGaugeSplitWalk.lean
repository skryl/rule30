import Rule30.TrackChimeFrostFlightGaugeSplitDelay

/-! The arm ticks agree exactly with Gauge. The two separated
sites are sampled before Gauge's calibrated adjacent sites. -/
namespace Rule30.TrackChime.Frost.Flight.Gauge.Split
open HiddenTile.Ivy.Fifo (Word)
open Ribbon (cell row edge Wake)
open HiddenTile.Ivy.Fifo (line cursor)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false
set_option maxHeartbeats 500000

def Send (P : CTS.Program) (x : Row) (e : Int) (i s : Nat) (b : Bool) (t : Nat) :=
  ∃q a v,Pair x e i s q a v ∧ Stencil.readPair v=some b ∧
    Advance x e q s b (Snap.pack (Point.slot P i b)) t

inductive Active (P : CTS.Program) (x : Row) (e : Int) : Nat → Nat → Prop
  | start {B} : Center.Edge x e → Wake x B → Active P x e 0 (B+4)
  | step {i s b t} : Active P x e i s → Send P x e i s b t → Active P x e (i+1) t

theorem link (P : CTS.Program) (w : Word) (i t : Nat) (b : Bool) :
    Send P (Ribbon.row w) (Ribbon.edge w) i (launch P w i) b t ↔
      Dispatch (Ribbon.row w) (Ribbon.edge w) i (launch P w i) b (Snap.pack (Point.slot P i b)) t := by
  have g := Online.atStart P w i
  have z : b=false → Snap.pack (Point.slot P i b)=0 := by intro v;rw [v];rfl
  have h (l : (line P w i).head?=some b) :
      Advance (Ribbon.row w) (Ribbon.edge w) (taps (3*i+1)) (launch P w i) b
        (Snap.pack (Point.slot P i b)) t ↔ t=launch P w (i+1) := by
    have e := Point.selected P w i l
    obtain ⟨d,u,v⟩ := List.exists_cons_of_ne_nil
      (show line P w i≠[] by intro y;rw [y] at l;contradiction)
    rw [v,List.head?_cons] at l
    cases l
    rw [v] at g
    rw [launch,advance g z,launch,e,Flight.spacing,v];rfl
  rw [rearm]
  constructor
  · rintro ⟨q,a,v,r,y,d⟩
    have l := (decode g r).1.symm.trans y
    rw [((literal g ..).mp r).1] at d
    exact ⟨l,(h l).mp d⟩
  rintro ⟨l,y⟩
  have v := (literal g _ _ _).mpr ⟨rfl,rfl,rfl⟩
  exact ⟨_,_,_,v,(decode g v).1.trans l,(h l).mpr y⟩

theorem arms (P : CTS.Program) (w : Word) (e : Int) (i t : Nat) :
    Active P (Ribbon.row w) e i t ↔ Armed P (Ribbon.row w) e i t := by
  constructor
  · intro h
    induction h with
    | start a y => exact .start a y
    | step _ y ih =>
      obtain ⟨rfl,_,rfl⟩ := sound ih
      exact .step ih ((link ..).mp y)
  intro h
  induction h with
  | start a y => exact .start a y
  | step v y ih =>
    obtain ⟨rfl,_,rfl⟩ := sound v
    exact .step ih ((link ..).mpr y)

end Rule30.TrackChime.Frost.Flight.Gauge.Split
