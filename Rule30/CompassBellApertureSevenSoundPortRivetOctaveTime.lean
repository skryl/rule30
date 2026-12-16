import Rule30.CompassBellApertureSevenSoundPortRivetOctaveSlots

/-! Physical command slots depend only on the input length.
The first two generations cost one tick per command. Optional
zero positions follow. The sentinel is displayed one tick
before the last register instruction. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Octave

def length (m : Nat) := 3*m+4
def submit (m : Nat) := 8*length m
def decideAt (m : Nat) := 8*(3*m+3)
def first (m : Nat) := Pin.first (submit m) 0
def laterAt (m i : Nat) := first m+13*(i/8)+i%8
def writeAt (m i : Nat) := start m+8*i
def place (m i : Nat) := Rail.location (length m) 0 (m+2+i)
def target (m : Nat) := Rail.location (length m) 0 (3*m+3)
def origin (m : Nat) := Rail.origin (length m) 0
def time (m k : Nat) :=
  if k<stop m then k else if k=stop m then decideAt m-1
  else if k=stop m+1 then decideAt m else laterAt m (k-endSlot m)

variable {m i j k : Nat}

theorem wait (m : Nat) : stop m<decideAt m ∧ decideAt m+8=submit m ∧ submit m<first m := by
  unfold stop batch start decideAt first Pin.first Pin.laps Pin.epoch submit length;omega

theorem stamp (m : Nat) : first m=10261+3120*m := by
  unfold first Pin.first Pin.laps Pin.epoch submit length;omega

theorem inlineAt (l : k<stop m) : time m k=k := if_pos l

theorem finalAt (m : Nat) :
    time m (stop m)=decideAt m-1 ∧ time m (stop m+1)=decideAt m ∧
    time m (endSlot m)=first m := by
  simp [time,endSlot,laterAt];omega

theorem atLoop (m i : Nat) : time m (endSlot m+i)=laterAt m i := by
  rw [time,if_neg (by unfold endSlot;omega),if_neg (by unfold endSlot;omega),
    if_neg (by unfold endSlot;omega),Nat.add_sub_cancel_left]

theorem increasing (m k : Nat) : time m k<time m (k+1) := by
  have a := wait m
  rcases (show k+1<stop m ∨ k+1=stop m ∨ k=stop m ∨ k=stop m+1 ∨ endSlot m≤k by
    unfold endSlot;omega) with l|l|l|l|l
  · rw [inlineAt (by omega),inlineAt l];omega
  · rw [inlineAt (by omega),l,(finalAt m).1];omega
  · rw [l,(finalAt m).1,(finalAt m).2.1];omega
  · rw [l,(finalAt m).2.1,show stop m+1+1=endSlot m by rfl,(finalAt m).2.2];omega
  obtain ⟨i,rfl⟩ : ∃i : Nat,k=endSlot m+i := ⟨k-endSlot m,by omega⟩
  rw [Nat.add_assoc,atLoop,atLoop];unfold laterAt;omega

theorem afterAt (l : i<j) (m : Nat) : time m i<time m j := by
  induction l with
  | refl => exact increasing m i
  | step _ ih => exact Nat.lt_trans ih (increasing m _)

theorem writeBefore (l : i<m) :
    writeAt m i+7<batch m ∧ writeAt m i+7<stop m ∧ writeAt m i+8<decideAt m := by
  unfold writeAt stop batch start decideAt;omega

theorem targetAt (m : Nat) : target m-6=Pin.site (submit m) 0 := by
  unfold target Rail.location Rail.origin submit length;omega

end Octave

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
