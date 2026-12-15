import Rule30.CompassBellCrestSeriesSignal

/-!
Recover the pass number from the age and the successive line
sizes. The stationary detector needs neither calculation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Series
open Pulse (Word)
open Plan (Target)
open Plan.Target (window)
open Aligned (frame Before First)
open Dial (Stream Equal Quiet Live Fault)
open Watched (alarm)

variable {p : Target} (a : Series p)

def scene (w : Word) (d : Nat) := Dial.scene (a.tests w) w (a.elapsed w d)
def depth (w : Word) (n : Nat) :=
  ((List.range (n+1)).find? (fun d => a.elapsed w d==n)).getD 0

def Correct {p : Target} (f : Word → Nat → p.Frame) :=
  ∀ w d,Before p (p.start w) d → f w d=frame p (p.start w) d

def result (f : Word → Nat → p.Frame) (z : Word × Nat) := f z.1 (a.depth z.1 z.2)
def read (f : Word → Nat → p.Frame) (v : Word) := (Dial.recover v).map (a.result f)

theorem age (w : Word) (d : Nat) : d≤a.elapsed w d := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    have g := a.grows w (Nat.lt_succ_self d)
    exact Nat.lt_of_le_of_lt ih g

theorem generation (w : Word) (d : Nat) : a.depth w (a.elapsed w d)=d := by
  have h : (List.range (a.elapsed w d+1)).find? (fun i => a.elapsed w i==a.elapsed w d)=some d := by
    rw [List.find?_range_eq_some,List.mem_range]
    refine ⟨by simp,Nat.lt_succ_of_le (a.age w d),?_⟩
    intro i l
    have := a.grows w l
    simp [Nat.ne_of_lt this]
  rw [depth,h];rfl

variable {w : Word} {d R : Nat} {f : Word → Nat → p.Frame}

theorem decoded (g : Correct f) (h : Before p (p.start w) d) :
    a.result f (w,a.elapsed w d)=frame p (p.start w) d := by
  simp only [result,generation]
  exact g _ _ h

theorem complete (g : Correct f) (h : Before p (p.start w) d)
    (l : Dial.radius w (a.elapsed w d)≤R) :
    a.read f (window (a.scene w d) R)=some (frame p (p.start w) d) := by
  rw [read,scene,Dial.complete (a.initial w) (a.live h) l]
  exact congrArg some (a.decoded g h)

theorem sound (g : Correct f) (h : Before p (p.start w) d) (R : Nat) :
    a.read f (window (a.scene w d) R)=some (frame p (p.start w) d) ∨
      a.read f (window (a.scene w d) R)=none := by
  rw [read,scene]
  rcases Dial.sound (a.initial _) (a.live h) (w:=w) R with e|e
  · rw [e];exact .inl (congrArg some (a.decoded g h))
  rw [e];exact .inr rfl

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Series
