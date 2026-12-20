import Rule30.LampStopBankFlags
import Rule30.GridRevisitPhaseWheelEditAlarm

/-!
A second physical read of the low bit during the next slot.
With high register zero, complementing this one cell switches the
entire suffix to the other low branch. The first strip will keep
the high register at zero. No edits occur on the ordinary orbit.
-/
namespace Rule30.LampStop.Bank
open TrackSpool.Quad (Q)
open TrackSpool.Duo (Action)
open Grid.Revisit.PhaseCounter
open HiddenTile.Register (detector)
set_option Elab.async false
set_option maxHeartbeats 2400000

def tick (i : Nat) := stamp i+117
def site (n l : Nat) := port n l-3
def swapped (q : Q) : Q := if q.hi then q else ⟨!q.lo,false⟩
def trial (x : Row) (n i l t : Nat) :=
  if t<tick i then run x t
  else run (Wheel.Edit.flip (run x (tick i)) (site n l)) (t-tick i)

theorem swap (q : Q) : Wheel.Edit.control (pack q)=pack (swapped q) := by
  rcases q with ⟨a,b⟩;cases a <;> cases b <;> rfl

theorem trigger (f : Q → Bool) (v : List Action) (q : Q) :
    Wheel.execute (script v f) (pack q)=1 ↔ f (scan q v)=true := by
  rw [script,append,act,judge,Wheel.correct,test,inverse]
  cases f (scan q v) <;> simp

theorem nonempty (v : List Action) (f : Q → Bool) :
    ∃ op r,script v f=op::r ∧ r.length+1=width v.length := by
  have l := total v f
  obtain ⟨op,r,d⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos
    (by rw [l,width];omega : 0<(script v f).length))
  rw [d,List.length_cons] at l
  exact ⟨op,r,d,l⟩

theorem visible (q : Q) (u v : List Action) (f : Q → Bool) :
    let x := board q (u++v) f
    let p := scan q u
    let j := site (u++v).length v.length
    run x (tick u.length) j=p.lo ∧ run x (tick u.length) (j+1)=(!p.hi) := by
  obtain ⟨h,w⟩ := ready q u v f
  obtain ⟨op,r,d,l⟩ := nonempty v f
  rw [Wheel.west,total,d,Wheel.tape] at w
  obtain ⟨a,b,_⟩ := Wheel.Edit.slot h w
  rw [←run_add,low] at a
  rw [←run_add,←Bool.not_not ((pack (scan q u)).val.testBit 1),high] at b
  dsimp only [site,tick]
  rw [show port (u++v).length v.length-3+1=port (u++v).length v.length-2 by omega]
  exact ⟨a,b⟩

theorem only (x : Row) (n i l : Nat) (j : Int) :
    trial x n i l (tick i) j≠run x (tick i) j ↔ j=site n l := by
  rw [trial,if_neg (by omega),Nat.sub_self,run,Wheel.Edit.flip,HiddenTile.Cascade.set]
  by_cases h : j=site n l <;> simp [h]

theorem later (u v : List Action) : tick u.length<date (u++v).length := by
  unfold date Dock.date HiddenTile.Turn.report tick stamp time width
  rw [List.length_append];omega

theorem changed (q : Q) (u v : List Action) (f : Q → Bool) (t : Nat) :
    detector.fires (trial (board q (u++v) f) (u++v).length u.length v.length t) ↔
      t=date (u++v).length ∧ f (scan (swapped (scan q u)) v)=true := by
  rw [trial]
  split
  · rw [fires]
    have d := later u v
    simp only [show ¬t=date (u++v).length by omega,false_and]
  obtain ⟨h,w⟩ := ready q u v f
  obtain ⟨op,r,d,l⟩ := nonempty v f
  rw [port,←l] at h w
  rw [d] at w
  have s := Wheel.Edit.trigger (t:=stamp u.length)
    (by rw [l,time,width,width,List.length_append,stamp];omega) h w (t-tick u.length)
  rw [←d,swap,trigger,l,Wheel.Edit.changed,←run_add,←tick,
    Nat.sub_add_cancel (by omega)] at s
  exact s

end Rule30.LampStop.Bank
