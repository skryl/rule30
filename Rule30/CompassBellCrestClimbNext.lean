import Rule30.CompassBellCrestClimbBody

/-!
Exact pass dynamics for all starting phases on the seven-bit
grid. Each coordinate independently scales by five halves
whenever the pass is silent.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb
open Pulse (Word)
open Rise (expand parity weight)
open Aligned (roots)

theorem evolution (p : Bool) (u : Body) (h : Even (scores p u)) :
    ∃ y v,finalPhase (phase p) (tape u)=phase y ∧
      output (phase p) (tape u)=tape v ∧ scores y v=(scores p u).map update := by
  cases u with
  | plain w => exact ⟨_,.plain (expand p w),(walk p w).1,(walk p w).2.2,rfl⟩
  | series a xs b =>
    rw [scores,evenCons,initialParity] at h
    have t := complete p a
    have r := moves _ b h.2
    refine ⟨parity false b,.series (expand p a) (xs.map (expand false)) (expand false b),?_⟩
    rw [tape,finalAppend,outputAppend,t.1,h.1,t.2.2.2 h.1,r.1,r.2,
      scores,scores,across _ _ _ h.1,weights _ h.2,List.map_cons]
    exact ⟨rfl,rfl,rfl⟩

def Carries (s : target.Frame) (z : List Int) :=
  ∃ p u, Matches s (phase p) (tape u) ∧ z=scores p u

variable {s : target.Frame} {z : List Int}

theorem tests (a : Carries s z) : width s=1+z.length ∧
    (¬target.reports s ↔ Even z) := by
  obtain ⟨p,u,h,rfl⟩ := a
  rw [width,rootsOf h,length,reports h,admissible];exact ⟨rfl,Iff.rfl⟩

theorem carry (a : Carries s z) (h : ¬target.reports s) :
    Carries (target.advance s) (z.map update) := by
  have e := (tests a).2.mp h
  obtain ⟨p,u,b,rfl⟩ := a
  obtain ⟨y,v,r,l,m⟩ := evolution p u e
  have g := move b
  rw [r,l] at g
  exact ⟨_,_,g,m.symm⟩

def upper (q : Phase) := decide (q.val=7)

theorem grid (q : Phase) (h : q.val%7=0) : q=phase (upper q) := by
  revert h q;decide

theorem next (w : Word) (h : (start w).val%7=0) :
    Carries (target.advance (target.start w)) (scores (upper (start w)) (parse (line w))) := by
  refine ⟨upper (start w),parse (line w),?_,rfl⟩
  rw [parsed,←grid _ h]
  exact first w

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb
