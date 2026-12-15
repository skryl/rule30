import Rule30.CompassBellApertureSevenSoundFrameMark

/-! The only edit in the diagnostic is to the occupied
head cell at the instant when Queue reaches the marked word. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Frame
open Rotor.Front.Pair.Compass.Queue
open Flare SparseTag Tower.Sentry
open Tower.Sentry renaming flip → flipCell

variable (xs : Bits) (n : Nat)

theorem flip (b : Bool) :
    edited xs n b=flipCell (run (physical xs n b) (opening xs n)) (position xs n) := by
  rw [edited,Canal.Fork.cut,(signal xs n b).1,liveRow]

theorem single (b : Bool) (i : Int) :
    edited xs n b i≠run (physical xs n b) (opening xs n) i ↔ i=position xs n := by
  by_cases h : i=position xs n <;> simp [flip,flipCell,Tower.trial,h]

theorem free (b : Bool) {y : Row}
    (h : ∀i<position xs n,y i=run (physical xs n b) (opening xs n) i) (j : Nat) :
    Shell.Input (view y j) (Shell.base (opening xs n) (40*stages xs+j)) (y (position xs n)) := by
  have g := (Shell.across (entered xs n b) j).1
  rw [Sound.live] at g
  have e : Shell.base (opening xs n) (40*stages xs+j)+33-533*↑j=position xs n := by
    unfold position Shell.base Shell.distance Canal.site;omega
  have w := Shell.same (y:=view y j) g (fun _ l => h _ (by omega))
  exact ⟨w.1,by rw [view,e]⟩

theorem switched (b : Bool) (j : Nat) :
    Shell.Input (view (edited xs n b) j) (Shell.base (opening xs n) (40*stages xs+j)) (!b) := by
  have v : ∀ i<position xs n,edited xs n b i=run (physical xs n b) (opening xs n) i := by
    intro i l
    rw [flip,flipCell,Tower.trial,if_neg (by omega)]
  have g := free xs n b v j
  rw [show edited xs n b (position xs n)=(!b) by
    rw [flip,flipCell,Tower.trial,if_pos rfl,(signal xs n b).2]] at g
  exact g

theorem reversal (b : Bool) (j : Nat) :
    alarmBit.eventually (view (edited xs n b) j) ↔ b=false :=
  (Shell.control (switched xs n b j)).1.trans (iff_of_eq (Bool.not_eq_true' b))

theorem sustained (j : Nat) :
    Landing.InPhase (view (edited xs n true) j) (opening xs n) :=
  Shell.kept (switched xs n true j)

theorem induced (j : Nat) :
    let y := view (edited xs n false) j
    let r := first xs n+1677*j-opening xs n
    alarmBit.fires (run y r) ∧ ∀i<r,face (run y i)=beat (opening xs n+i) := by
  rw [show first xs n+1677*j=Shell.date (opening xs n) (40*stages xs+j) by unfold first Shell.date;omega]
  exact Shell.changed (switched xs n false j)

theorem absent (j : Nat) : ¬alarmBit.eventually (view (edited xs n true) j) :=
  fun h => Bool.false_ne_true ((reversal xs n true j).mp h).symm


theorem reversalBoth (b : Bool) (j : Nat) :
    let y := view (edited xs n b) j
    (Two.alarm.eventually y ↔ b=false) ∧ (Two.hears y ↔ b=false) ∧
      (Echo.hears y ↔ b=false) ∧ (b=true → Two.QuietBoth y (opening xs n)) :=
  Two.switched (switched xs n b j)

theorem inducedBoth (j : Nat) :
    let y := view (edited xs n false) j
    let r := first xs n+1677*j-opening xs n
    Echo.triple.fires (run y (r+12)) ∧ Echo.low (run y (r+12)) ∧
      Two.alarm.fires (run y (r+98)) ∧ Two.low (run y (r+97)) := by
  rw [show first xs n+1677*j=Shell.date (opening xs n) (40*stages xs+j) by unfold first Shell.date;omega]
  exact Two.induced (switched xs n false j)

end Rule30.Watched.Control.Seven.Edge.Sound.Frame
