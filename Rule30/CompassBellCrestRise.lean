import Rule30.CompassBellCrestRiseCommand

/-!
Complete construction for the growing signed walk inputs.
The physical comparisons do not call the passive reader.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Rise
open Pulse (Word)
open Aligned (frame Before First)
open Plan.Target (window)
open Watched (alarm)

def system : Dial.System target seed where
  tests := tests
  start w := by rw [tests,parsed]; exact filled _
  current w d h := by rw [tests,parsed];exact compare h
  readout := recover
  accurate := fun _ _ h => correct h

def construction := system.construction

theorem exact (w : Word) : alarm.eventually (row w) ↔
    Halts CTS.next target.marked (CTS.initial target.prog (seed w)) :=
  system.exact w

theorem classification (w : Word) :
    Halts CTS.next target.marked (CTS.initial target.prog (seed w)) ↔
      w.count true≠w.count false := (exact w).symm.trans (verdict w)

def scene (w : Word) (d : Nat) := run (row w) (400*d)

theorem complete {w : Word} {d R : Nat} (h : Ready w d) (l : 16+2*(3*w.length+6)+2000*d≤R) :
    construction.read (window (scene w d) R)=some (current w d) := by
  rw [scene,encoded]
  have t : Dial.radius (seed w) d≤R := by rw [Dial.radius,Dial.stop,length];exact l
  change (Dial.recover (window (Dial.scene (table w) (seed w) d) R)).map
    (fun r => recover r.1 r.2)=_
  rw [Dial.complete (filled _) (before.mpr h) t,Option.map,correct h]

theorem sound {w : Word} {d : Nat} (h : Ready w d) (R : Nat) :
    construction.read (window (scene w d) R)=some (current w d) ∨
      construction.read (window (scene w d) R)=none := by
  rw [scene,encoded]
  have e := Dial.sound (filled _) (before.mpr h) (w:=seed w) R
  change let v := (Dial.recover (window (Dial.scene (table w) (seed w) d) R)).map (fun r => recover r.1 r.2)
    v=some (current w d) ∨ v=none
  rcases e with f|f
  · rw [f,Option.map,correct h]
    exact .inl rfl
  rw [f];exact .inr rfl

theorem certificate : ∃ c : target.Construction seed,
    c.enc=code ∧ c.det=alarm ∧ c.ticks=(fun _ => 400) ∧
      ∀ w,c.det.eventually (c.enc.row (seed w)) ↔
        Halts CTS.next target.marked (CTS.initial target.prog (seed w)) :=
  ⟨construction,rfl,rfl,rfl,exact⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Rise
