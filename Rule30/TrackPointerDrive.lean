import Rule30.TrackPointerCausal

namespace Rule30.TrackPointer
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle

variable {P : CTS.Program} {p : Nat → Int}

/-- Reachable cycles, including the last cycle if it reports. -/
inductive Reach (p : Nat → Int) : Nat → State P → Prop where
  | start : Reach p 0 (Init P p)
  | step {s t : Nat} {q r : State P} (g : Reach p s q) (w : Cycle p s q t r) :
      Reach p t r

/-- A real write in this controller. The scan and the timer share
the same start and decision ticks, and the rule is not empty. -/
def Drive (p : Nat → Int) (s : Nat) (q : State P) (t : Nat) :=
  ∃a c,Scan p s q.mark a c ∧ TrackNeedle.update p a c q≠[] ∧
    Timer p (trips (TrackNeedle.update p a c q)) a c t

variable {u : Word} {s t : Nat} {q r : State P} {c : CTS.Config P}

theorem shrinks (g : Valid u s q c) (w : Cycle (reading u) s q t r) :
    (CTS.next c).tape.length<c.tape.length ∨ Drive (reading u) s q t := by
  obtain ⟨a,_,j,k,f,d,y,z⟩ := g
  obtain ⟨b,_,i,n,v,_,_,l⟩ := w
  cases c with
  | mk m v' =>
    cases v' with
    | nil => simp_all [CTS.halted]
    | cons bit v' =>
      change q.phase=m at a
      subst m
      change epoch u+k=launch j (bit::v') at d
      have e := Queue.aligned j (bit::v')
      rw [←d] at e
      have x : Scan (reading u) s q.mark (k+2^j) (k+3*2^j) := by
        rw [f];exact times _ _ y z e
      obtain ⟨rfl,rfl⟩ := v.unique x
      unfold Wait at l
      split at l
      next h =>
        rw [TrackNeedle.update,(measured d).1] at h
        left;rw [advancePhase,h];simp
      next h => exact .inr ⟨_,_,v,h,l.2.1⟩

end Rule30.TrackPointer
