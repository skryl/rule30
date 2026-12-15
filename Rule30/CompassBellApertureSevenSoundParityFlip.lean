import Rule30.CompassBellApertureSevenSoundParityAlarm

/-! The parity output has a one-cell causal test at the actual
generated launch. The test needs no compensating edits. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Balance
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry
open Tower.Sentry renaming flip → flipCell
open SparseTag (Bits)

def edited (v : Bits) := Canal.Fork.cut (clock v) (site (visits v)) (time v)

theorem flip (v : Bits) :
    edited v=flipCell (run (physical v) (time v)) (pin v) := by
  rw [edited,Canal.Fork.cut,position,(timing v).2.2]

theorem single (v : Bits) (i : Int) :
    edited v i≠run (code.row v) (time v) i ↔ i=pin v := by
  by_cases h : i=pin v <;> simp [encoded,flip,flipCell,Tower.trial,h]

namespace Final
variable {v : Bits} {b : Bool}

theorem erased (h : Final v true) :
    let c := clock v
    ¬c.Mark 4 0 (Canal.Fork.viewed c (site (visits v)) (time v) 0) := by
  have e : (clock v).E+age v=Rotor.Front.Pair.Compass.Queue.launch (3*visits v) [true] := h.date
  exact Canal.Fork.noMark e
    (Canal.Fork.contrast (t:=time v) (d:=0) (m:=age v) rfl) _ _

theorem free (h : Final v b) {y : Row}
    (e : ∀i<pin v,y i=run (physical v) (time v) i) (j : Nat) :
    Shell.Input (view y j) (Shell.base (time v) (offset v+j)) (y (pin v)) := by
  have g := (Shell.across h.entered j).1
  rw [Sound.live] at g
  have a : Shell.base (time v) (offset v+j)+33-533*↑j=pin v := by
    unfold pin Shell.base Shell.distance Canal.site;omega
  have w := Shell.same (y:=view y j) g (fun _ l => e _ (by omega))
  exact ⟨w.1,by rw [view,a]⟩

theorem switched (h : Final v b) (j : Nat) :
    Shell.Input (view (edited v) j) (Shell.base (time v) (offset v+j)) (!b) := by
  have e : ∀i<pin v,edited v i=run (physical v) (time v) i := by
    intro i l
    rw [flip,flipCell,Tower.trial,if_neg (by omega)]
  have g := h.free e j
  have a : run (physical v) (time v) (pin v)=b := h.entered.2
  rw [show edited v (pin v)=(!b) by
    rw [flip,flipCell,Tower.trial,if_pos rfl,a]] at g
  exact g

theorem reversal (h : Final v b) (j : Nat) :
    let y := view (edited v) j
    (Two.alarm.eventually y ↔ b=false) ∧ (Two.hears y ↔ b=false) ∧
      (Echo.hears y ↔ b=false) ∧ (b=true → Two.QuietBoth y (time v)) :=
  Two.switched (h.switched j)

theorem preserved (h : Final v true) (j : Nat) :
    let y := view (edited v) j
    Landing.InPhase y (time v) ∧ Two.QuietBoth y (time v) ∧
      ¬alarmBit.eventually y :=
  ⟨Shell.kept (h.switched j),(h.reversal j).2.2.2 rfl,fun g =>
    Bool.false_ne_true ((Shell.control (h.switched j)).1.mp g)⟩

theorem induced (h : Final v false) (j : Nat) :
    let y := view (edited v) j
    let r := first v+1677*j-time v
    alarmBit.fires (run y r) ∧ (∀i<r,face (run y i)=beat (time v+i)) ∧
      Echo.triple.fires (run y (r+12)) ∧ Echo.low (run y (r+12)) ∧
      Two.alarm.fires (run y (r+98)) ∧ Two.low (run y (r+97)) := by
  rw [show first v+1677*j=Shell.date (time v) (offset v+j) by unfold first Shell.date;omega]
  have a := Shell.changed (h.switched j)
  exact ⟨a.1,a.2,Two.induced (h.switched j)⟩

end Final
end Rule30.Watched.Control.Seven.Edge.Sound.Balance
