import Rule30.CompassBellCrestDriftFrame
import Rule30.CompassBellCrestPilot

/-!
Read live frames of the pilot and every two-residue table without
replaying source transitions. These use the existing boards and
detectors unchanged. Their only extra work is passive readout.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Drift
open Plan (Target pilot)
open Plan.Target (window)
open Pulse (Word)
open Aligned (Before frame)
open Uniform (Pattern)
open Padded (offset)

variable {p : Target} (a : Pattern p)

def construction (upper : Bool) : p.Construction (id : Word → Word) :=
  a.deck.construction a.correct upper

theorem complete (b : Deck p) {w : Word} {d R : Nat} (h : Before p (p.start w) d)
    (l : Scope.radius (b.address w) (offset p w d)≤R) :
    b.read a.recover (window (b.scene w d) R)=some (frame p (p.start w) d) :=
  b.complete a.correct h l

theorem sound (b : Deck p) {w : Word} {d : Nat} (h : Before p (p.start w) d) (R : Nat) :
    b.read a.recover (window (b.scene w d) R)=some (frame p (p.start w) d) ∨
      b.read a.recover (window (b.scene w d) R)=none :=
  b.sound a.correct h R

def sample : Pattern pilot where
  stride := 2
  weight := 1
  lengths := by decide
  counts := by decide

def pilotConstruction (upper : Bool) : pilot.Construction (id : Word → Word) :=
  Trial.deck.construction sample.correct upper

theorem pilotCertificate (upper : Bool) :
    ∃ c : pilot.Construction (id : Word → Word),
      c.enc=Trial.deck.code ∧ c.det=Padded.detector upper ∧
      c.read=Trial.deck.read sample.recover ∧
      ∀ w, c.det.eventually (c.enc.row w) ↔
          Halts CTS.next pilot.marked (CTS.initial pilot.prog w) :=
  ⟨pilotConstruction upper,rfl,rfl,rfl,fun w => ((pilotConstruction upper).correct w).symm⟩

theorem certificate (upper : Bool) :
    ∃ c : p.Construction (id : Word → Word),
      c.enc=a.deck.code ∧ c.det=Padded.detector upper ∧
      c.read=a.deck.read a.recover ∧
      ∀ w, c.det.eventually (c.enc.row w) ↔
          Halts CTS.next p.marked (CTS.initial p.prog w) :=
  ⟨construction a upper,rfl,rfl,rfl,fun w => ((construction a upper).correct w).symm⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Drift
