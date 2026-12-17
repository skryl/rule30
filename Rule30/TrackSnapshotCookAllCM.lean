import Rule30.TrackSnapshotCookCM
import Rule30.TrackSnapshotCookAll

/-! Necessary length bounds on the actual universal inputs. Even a
family of candidate words cannot include one short word if any
arbitrarily late occurrence of a member suffices to signal a halt. -/
namespace Rule30.TrackSnapshotCook
open Cook (Marker)
open TrackQuorum.Pursuit (wheel revolving)
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 1300000

variable {m : Marker}

theorem universal (h : Short m) (p : Two.CM.Table) (s : Two.CM.State) :
    Often m (fixed p s) ∧ Often m (twin p s) :=
  ⟨allWords Fixed.source (input p s) (Nat.le_of_eq Fixed.eight.symm) h,
   allWords Twin.Fixed.program (Twin.Fixed.seed (Two.CM.program p) (Two.CM.start p s))
    (Nat.le_of_eq (show Twin.Fixed.program.size=8 by rfl).symm) h⟩

theorem obstruction (h : Short m) : Fails m fixed ∧ Fails m twin := by
  obtain ⟨t,i,_,_,_,a⟩ := samples h
  exact excludes ⟨t,i,a⟩

/-- If any accepted marker appearing arbitrarily late implies termination,
every accepted spatial word has length ≥15 and every temporal one ≥16.
There is no sufficiency assertion at those lengths. -/
theorem minimum (accept : Marker → Prop)
    (safe : ∀ (p : Two.CM.Table) (s : Two.CM.State) (v : Marker), accept v →
      Often v (fixed p s) → Two.CM.Terminates p s)
    (a : accept m) : Mask.width m.axis+1≤m.word.length := by
  by_cases h : m.word.length≤Mask.width m.axis
  · exact False.elim (revolving 0 0 (safe wheel ⟨0,0,0⟩ m a
      (universal h wheel ⟨0,0,0⟩).1))
  omega

end Rule30.TrackSnapshotCook
