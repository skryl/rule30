import Rule30.CompassBellApertureSevenSoundTwins
import Rule30.CompassBellApertureSevenSoundBatch

/-! One and two-site tests at every western station, on
the original Current Queue computation. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Two
open Rotor.Front.Pair.Compass
open Queue.Flare
open SparseTag

variable {x : Row} {t m : Nat} {b : Bool}

theorem multiple (h : Shell.At x t m b) :
    if b=true then Echo.Error x (Shell.date t m+13) ∧ Both x (Shell.date t m+98)
    else Echo.steady x ∧ steady x := by
  cases b
  · exact ⟨Echo.continued (Shell.start h) (Shell.silent h),silentInput h⟩
  exact ⟨Echo.carry (Shell.start h) (Shell.broken h) (by unfold Shell.date;omega),direct h⟩

theorem echo (h : Shell.At x t m b) :
    (Echo.hears x ↔ b=true) ∧ (Echo.triple.eventually x ↔ b=true) := by
  cases b
  · have g := Echo.continued (Shell.start h) (Shell.silent h)
    exact ⟨iff_of_false (Echo.safe g) (by decide),iff_of_false (Echo.absent g) (by decide)⟩
  have g := Echo.along (Shell.start h) (Shell.broken h) (by unfold Shell.date;omega)
  have z := Echo.carry (Shell.start h) (Shell.broken h) (by unfold Shell.date;omega)
  exact ⟨iff_of_true z.first.1 rfl,iff_of_true ⟨_,g.1⟩ rfl⟩

variable (xs : Bits) (n : Nat) (b : Bool) (j : Nat)

theorem current :
    let x := view (Current.code.row (Tide.raw xs n b)) j
    let u := Shell.date (Tide.time xs n) j
    if b=true then Echo.Error x (u+13) ∧ Both x (u+98)
    else Echo.steady x ∧ steady x := by
  rw [Current.encoded]
  have g := Shell.across (Current.entered xs n b) j
  rw [Nat.zero_add] at g
  exact multiple g

theorem detects :
    let w := Tide.raw xs n b
    let x := view (Current.code.row w) j
    let mark := Reaches (CTS.initial SparseTag.program w)
    (Two.alarm.eventually x ↔ mark) ∧ (hears x ↔ mark) ∧
    (inlet.eventually x ↔ mark) ∧ (Echo.hears x ↔ mark) ∧
    (Echo.triple.eventually x ↔ mark) := by
  dsimp only
  rw [Current.encoded,Tide.source]
  have h := Shell.across (Current.entered xs n b) j
  have g := output h
  exact ⟨g.1,g.2.1,g.2.2,echo h⟩

theorem irregular :
    ¬Ring.Peak.Color.regular (fun w => Two.alarm.eventually (view (Current.code.row w) j)) ∧
    ¬Ring.Peak.Color.regular (fun w => hears (view (Current.code.row w) j)) ∧
    ¬Ring.Peak.Color.regular (fun w => Echo.hears (view (Current.code.row w) j)) := by
  refine ⟨Tide.nonregular [] 1 (by decide) ?_,Tide.nonregular [] 1 (by decide) ?_,
    Tide.nonregular [] 1 (by decide) ?_⟩
  · exact fun n _ b => ((detects [] n b j).1.trans (Tide.source [] n b))
  · exact fun n _ b => ((detects [] n b j).2.1.trans (Tide.source [] n b))
  exact fun n _ b => ((detects [] n b j).2.2.2.1.trans (Tide.source [] n b))

end Rule30.Watched.Control.Seven.Edge.Sound.Two
