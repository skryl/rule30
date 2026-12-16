import Rule30.TrackChimeFrostFlightGaugeFlatDelay

namespace Rule30.TrackChime.Frost.Flight.Gauge.Flat
open HiddenTile.Ivy.Fifo (Word)
open Ribbon (cell row edge Wake)
open HiddenTile.Ivy.Fifo (line cursor)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

/-! The reader can carry the active depth through each dispatch.
The eight-return comparison starts after any append delay. -/

def Advance (x : Row) (e : Int) (d s k : Nat) (b : Bool) (t c : Nat) :=
  ∃r,Append x e s k r ∧ Split.Hits (Stable x e d) r (if b then 16 else 15) t ∧
    ∃v,Split.Hits (Stable x e d) r 8 v ∧ Difference x e r v c

def Send (P : CTS.Program) (x : Row) (e : Int) (i d s : Nat) (b : Bool) (t c : Nat) :=
  read x e d s=some b ∧ Advance x e d s (Snap.pack (Point.slot P i b)) b t c

inductive Active (P : CTS.Program) (x : Row) (e : Int) : Nat → Nat → Nat → Prop
  | start {B d} : Center.Edge x e → Wake x B → Nearest x e 2 d → Active P x e 0 d (B+4)
  | send {i d s b t c} : Active P x e i d s → Send P x e i d s b t c → Active P x e (i+1) c t

theorem advance {w u : Word} {i n : Nat} {b : Bool}
    (g : Online.At w i (b::u) n) (k t c : Nat) :
    Advance (Ribbon.row w) (Ribbon.edge w) (Ribbon.depth i) (Arm w i n) k b t c ↔
      t=Arm w (i+1) (Point.direct i n b+k*Online.period i (b::u)) ∧ c=Ribbon.depth (i+1) := by
  have a := (quiet ..).mpr (Split.cold g k)
  simp only [Advance,append g,exists_eq_left]
  rw [step _ _ _ _ _ a,move _ _ _ _ a]
  rw [Arm,Arm,Point.direct,stretched]
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

theorem link (P : CTS.Program) (w : Word) (i t c : Nat) (b : Bool) :
    Send P (Ribbon.row w) (Ribbon.edge w) i (Ribbon.depth i) (launch P w i) b t c ↔
      Dispatch (Ribbon.row w) (Ribbon.edge w) i (launch P w i) b (Snap.pack (Point.slot P i b)) t ∧
      c=Ribbon.depth (i+1) := by
  have g := Online.atStart P w i
  rw [Send,rearm,launch,decode g,and_assoc]
  apply and_congr_right
  intro l
  have e := Point.selected P w i l
  obtain ⟨d,u,v⟩ := List.exists_cons_of_ne_nil
    (show line P w i≠[] by intro z;rw [z] at l;contradiction)
  rw [v,List.head?_cons] at l
  cases l
  rw [v] at g
  rw [advance g,launch,e,Flight.spacing,v]
  rfl

theorem arms (P : CTS.Program) (w : Word) (e : Int) (i d t : Nat) :
    Active P (Ribbon.row w) e i d t ↔ Armed P (Ribbon.row w) e i t ∧ d=Ribbon.depth i := by
  constructor
  · intro h
    induction h with
    | start a y z =>
      subst_vars
      rw [Ribbon.marker a] at z
      exact ⟨.start a y,(nearest _ 1 _).mp z⟩
    | send _ y ih =>
      obtain ⟨g,rfl⟩ := ih
      obtain ⟨rfl,_,rfl⟩ := sound g
      exact ⟨.step g ((link ..).mp y).1,((link ..).mp y).2⟩
  rintro ⟨h,rfl⟩
  induction h with
  | start a y =>
    rw [Ribbon.marker a] at *
    exact .start a y ((nearest _ 1 _).mpr rfl)
  | step v y ih =>
    obtain ⟨rfl,_,rfl⟩ := sound v
    exact .send ih ((link ..).mpr ⟨y,rfl⟩)

end Rule30.TrackChime.Frost.Flight.Gauge.Flat
