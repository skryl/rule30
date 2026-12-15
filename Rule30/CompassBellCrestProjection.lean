import Rule30.CompassBellCrestProjectionFrame

/-!
A second reader for the same physical encoding and detectors.
The complete padded frame is read by independent rooted paths.
The decoder never executes a cyclic tag command or advances a
source frame. Alignment and silence are used only in the proof.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Projection
open Pulse (Word)
open Plan (Target)
open Plan.Target (window)
open Aligned (Fits Before frame)
open Padded (address offset original scene)

def result (p : Target) (r : Word × Nat) : p.Frame :=
  let w := original p r.1
  recover p w (Padded.depth p w r.2)

def read (p : Target) (v : Word) := (Scope.recover v).map (result p)

variable {p : Target} {w : Word} {d : Nat}

theorem decoded (a : Fits p) (h : Before p (p.start w) d) :
    result p (address p w,offset p w d)=frame p (p.start w) d := by
  simp only [result,Padded.input,Padded.generation]
  exact recovered a h

theorem agrees (a : Fits p) (h : Before p (p.start w) d) (R : Nat) :
    read p (window (scene p w d) R)=Padded.read p (window (scene p w d) R) := by
  rw [read,Padded.read,scene]
  rcases Scope.sound (Padded.live a h) R with e|e
  · rw [e]
    exact congrArg some ((decoded a h).trans (Padded.decoded ..).symm)
  rw [e];rfl

def construction (a : Fits p) (upper : Bool) : p.Construction (id : Word → Word) :=
  { Padded.construction a upper with
    read := read p
    complete := by
      rintro _ _ ⟨w,d,h,rfl,rfl⟩
      refine ⟨Scope.radius (address p w) (offset p w d),?_⟩
      rw [agrees a h,Padded.complete a h (Nat.le_refl _)]
    sound := by
      rintro _ _ ⟨w,d,h,rfl,rfl⟩ R v e
      rw [agrees a h] at e
      rcases Padded.sound a h R with g|g
      · exact Option.some.inj (e.symm.trans g)
      rw [e] at g;contradiction }

theorem isolated {v : Word} (a : Fits p) (h : Before p (p.start w) d)
    (g : Before p (p.start v) d) (l : w.length=v.length) (i : Nat)
    (e : w[i/p.width^d]?=v[i/p.width^d]?) :
    (frame p (p.start w) d).cells[i]?.getD none=
      (frame p (p.start v) d).cells[i]?.getD none := by
  rw [lookupCell a h,lookupCell a g,single l _ e]

theorem certificate (upper : Bool) :
    ∀ p : Target, Fits p →
      ∃ c : p.Construction (id : Word → Word),
        c.det=Padded.detector upper ∧ c.enc=Padded.code p ∧ c.read=read p ∧
        c.ticks=Padded.ticks p ∧ ∀ w, c.det.eventually (c.enc.row w) ↔
          Halts CTS.next p.marked (CTS.initial p.prog w) :=
  fun _ a => ⟨construction a upper,rfl,rfl,rfl,rfl,fun w => ((construction a upper).correct w).symm⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Projection
