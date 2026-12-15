import Rule30.ForwardLoomDepthGeneration
import Rule30.ForwardLoomPhaseErase

/-! One-cell intervention at the genuine later mark. It erases
both the physical report and all high-head parses at contact. -/
namespace Rule30.SparseTag.Depth
open ForwardLoom.Scale (detector)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (state)

def altered (m : Nat) : Row := fun i => edit m m true (i+↑(ticks (size m m)))

variable (m : Nat) (b : Bool)

theorem position :
    (clock m m b).tap (address m+1)+↑(ticks (size m m))=(station m m).point := by
  have h := (contact m m b).2.1
  rw [center,(geometry m m).1] at h
  exact h

theorem front :
    Rightmost (altered m) ((clock m m true).row (age m))
      ((clock m m true).tap (address m+1)) := by
  have h (i : Int) : (clock m m true).row (age m) i=
      run (start m m true) (station m m).ticks (i+↑(ticks (size m m))) := by
    rw [Clock.row,Ruler.frame,(geometry m m).1,timed m true,(contact m m true).1]
  constructor
  · rw [altered,h,position]
    exact (single ..).mpr rfl
  intro i hi
  rw [altered,h]
  exact Classical.byContradiction fun a => by
    have h := (single ..).mp a
    have := position m true
    omega

theorem noHigh (i : Nat) (v : Bits) :
    (clock m m true).parse (altered m) i (true::v)=false := by
  have a : (clock m m true).E+age m=launch (address m) (payload m true) := arrival m
  rw [payload] at a
  exact Clock.erased a (front m) i v

theorem diagnostic :
    let c := clock m m true
    let w := raw m m true
    let i := index m
    let s := state program w i
    let t := decision (size m m)+612
    Mark s ∧ (∀j<i,¬Mark (state program w j)) ∧
      c.parse (c.row (age m)) (3*i) s.tape=true ∧
      (∀ j v,c.parse (altered m) j (true::v)=false) ∧
      (∀ u,detector.fires (run (code.row w) u) ↔ u=t) ∧
      ¬detector.eventually (edit m m true) := by
  dsimp only
  refine ⟨(firstMark m).1,(firstMark m).2,?_,noHigh m,?_,?_⟩
  · rw [generated]
    exact current m
  · intro u
    rw [encoded,returnTime];simp
  rw [intervention]
  simp

end Rule30.SparseTag.Depth
