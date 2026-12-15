import Rule30.CompassBellCrestClimbAge

/-!
The same trajectory supports direct frame and individual slot
queries. On a live pass every sufficiently large finite window
returns the right answer. Smaller windows may fail cleanly.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb.Path
open Pulse (Word)
open Plan (Target Slot)
open Plan.Target (window)
open Watched (alarm)

def inspect (i : Nat) (v : Word) :=
  (Dial.recover v).map (fun z => readSlot z.1 (age z.1 z.2) i)

variable {w : Word} {d R : Nat}

theorem complete (h : Ready w d) (l : Dial.radius w (series.elapsed w d)≤R) :
    read (window (series.scene w d) R)=some (current w d) := by
  rw [read,Series.scene,Dial.complete (series.initial w) (series.live h) l,Option.map,decoded]

theorem sound (h : Ready w d) (R : Nat) :
    read (window (series.scene w d) R)=some (current w d) ∨
      read (window (series.scene w d) R)=none := by
  rw [read,Series.scene]
  rcases Dial.sound (series.initial w) (series.live h) (w:=w) R with b|b
  · rw [b,Option.map,decoded];exact .inl rfl
  rw [b];exact .inr rfl

theorem individual (h : Ready w d) (i R : Nat) :
    let a := inspect i (window (series.scene w d) R)
    let b := some ((current w d).cells[i]?.getD none)
    (a=b ∨ a=none) ∧ (Dial.radius w (series.elapsed w d)≤R → a=b) := by
  dsimp only
  rw [inspect,Series.scene,readAt]
  constructor
  · rcases Dial.sound (series.initial w) (series.live h) (w:=w) R with s|s
    · simp only [s,Option.map,inverse];exact .inl trivial
    rw [s];exact .inr rfl
  intro l
  simp only [Dial.complete (series.initial w) (series.live h) l,Option.map,inverse]

def construction : target.Construction (id : Word → Word) := { Climb.construction with
  read := read
  complete := by
    rintro _ _ ⟨w,d,h,rfl,rfl⟩
    exact ⟨_,complete h (Nat.le_refl _)⟩
  sound := by
    rintro _ _ ⟨w,d,h,rfl,rfl⟩ R v e
    rcases sound h R with b|b
    · exact Option.some.inj (e.symm.trans b)
    rw [b] at e;contradiction
}

theorem certificate : ∃ c : target.Construction (id : Word → Word),
    c.enc=code ∧ c.det=alarm ∧ c.read=read ∧
    c.ticks=(fun s => 400*Climb.width s) ∧
      ∀ w,c.det.eventually (c.enc.row w) ↔ reaches w :=
  ⟨construction,rfl,rfl,rfl,rfl,Climb.exact⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb.Path
