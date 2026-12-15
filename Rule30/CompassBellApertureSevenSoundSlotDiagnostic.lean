import Rule30.CompassBellApertureSevenSoundSlotAlarm

/-! Flip only the exposed head cell at the actual first
marked launch. All western receivers keep both rhythms forever.
Every negative companion instead produces the pulse on a flip. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Transfer
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry
open Tower.Sentry renaming flip → flipCell
open SparseTag (Bits)

def edited (v : Bits) := Canal.Fork.cut (clock v) (site (level v)) (time v)

theorem flip (v : Bits) :
    edited v=flipCell (run (physical v) (time v)) (pin v) := by
  rw [edited,Canal.Fork.cut,position,(seed _).2]

theorem single (v : Bits) (i : Int) :
    edited v i≠run (code.row v) (time v) i ↔ i=pin v := by
  by_cases h : i=pin v <;> simp [encoded,flip,flipCell,Tower.trial,h]

namespace Data
variable (a : Data) (p : Nat) (l : p≤a.m)
include l

theorem erased :
    let v := a.raw p true
    let c := clock v
    ¬c.Mark 14 3 (Canal.Fork.viewed c (site a.n) (time v) 0) := by
  let v := a.raw p true
  have g : (clock v).E+age v=rank a.n := by
    rw [(seed v).1];exact a.arrival p l true
  rw [rank,SparseTag.Tide.rank,SparseTag.Ratio.payload] at g
  exact Canal.Fork.noMark g
    (Canal.Fork.contrast (t:=time v) (d:=0) (m:=age v) (by rw [rate,time,Nat.add_zero])) _ _

omit l in
theorem free {x y : Row} {t m : Nat} {b : Bool} (h : Shell.At x t m b)
    (e : ∀i<Shell.base t m+33,y i=run x t i) (j : Nat) :
    Shell.Input (view y j) (Shell.base t (m+j)) (y (Shell.base t m+33)) := by
  have g := (Shell.across h j).1
  rw [Sound.live] at g
  have u : Shell.base t (m+j)+33-533*↑j=Shell.base t m+33 := by
    unfold Shell.base Shell.distance Canal.site;omega
  have w := Shell.same (y:=view y j) g (fun _ r => e _ (by omega))
  exact ⟨w.1,by rw [view,u]⟩

theorem switched (b : Bool) (j : Nat) :
    let v := a.raw p b
    Shell.Input (view (edited v) j) (Shell.base (time v) (offset v+j)) (!b) := by
  let v := a.raw p b
  have e : ∀i<pin v,edited v i=run (physical v) (time v) i := by
    intro i r
    rw [flip,flipCell,Tower.trial,if_neg (by omega)]
  have g := free (a.entered p l b) e j
  have u : run (physical v) (time v) (pin v)=b := (a.entered p l b).2
  change Shell.Input _ _ (edited v (pin v)) at g
  rw [show edited v (pin v)=(!b) by
    rw [flip,flipCell,Tower.trial,if_pos rfl,u]] at g
  exact g

theorem reversal (b : Bool) (j : Nat) :
    let v := a.raw p b
    let y := view (edited v) j
    (Two.alarm.eventually y ↔ b=false) ∧ (Two.hears y ↔ b=false) ∧
      (Echo.hears y ↔ b=false) ∧ (b=true → Two.QuietBoth y (time v)) :=
  Two.switched (a.switched p l b j)

theorem preserved (j : Nat) :
    let v := a.raw p true
    let y := view (edited v) j
    Landing.InPhase y (time v) ∧ Two.QuietBoth y (time v) ∧ ¬alarmBit.eventually y :=
  ⟨Shell.kept (a.switched p l true j),(a.reversal p l true j).2.2.2 rfl,
    fun g => Bool.false_ne_true ((Shell.control (a.switched p l true j)).1.mp g)⟩

theorem induced (j : Nat) :
    let v := a.raw p false
    let y := view (edited v) j
    let r := first v+1677*j-time v
    alarmBit.fires (run y r) ∧ (∀i<r,face (run y i)=beat (time v+i)) ∧
      Echo.triple.fires (run y (r+12)) ∧ Echo.low (run y (r+12)) ∧
      Two.alarm.fires (run y (r+98)) ∧ Two.low (run y (r+97)) := by
  let v := a.raw p false
  dsimp only
  rw [show first (a.raw p false)+1677*j=Shell.date (time v) (offset v+j) by
    unfold v first Shell.date;omega]
  have g := Shell.changed (a.switched p l false j)
  exact ⟨g.1,g.2,Two.induced (a.switched p l false j)⟩

end Data
end Rule30.Watched.Control.Seven.Edge.Sound.Transfer
