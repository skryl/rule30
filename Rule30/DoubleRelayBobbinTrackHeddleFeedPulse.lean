import Rule30.DoubleRelayBobbinTrackHeddleFeedCircuit

/-! For every two-counter input, an indexed family of finite programs on one fixed exterior. Each selected output is an actual appended bit and the ordinary local gates decode it. The installation still depends on the selected index. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Feed
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Flare (Base bit inspect interior)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Fir (view view_run)
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false
set_option maxHeartbeats 2000000

namespace Pulse
open Reader.Jobs (Job service payload accepts)

variable (a : Job)
def index (k : Nat) := service.rank ((payload a).length+k)
def board (k : Nat) := row service.source (payload a) (index a k) direct
def entry (k : Nat) := date service.source (payload a) (index a k)
def sampleAt (k : Nat) := run (board a k) (entry a k)
def decision (k : Nat) := read (sampleAt a k)

theorem marked (k : Nat) : Ready (sampleAt a k) := ready ..

theorem value (k : Nat) :
    decision a k=heads service.source (service.payload a) (service.rank ((payload a).length+k)) :=
  (response _ _ _ (service.ongoing a)).1

theorem test (k : Nat) :
    read (set (sampleAt a k) (!(sampleAt a k 2)))=(!decision a k) := by
  exact (response _ _ _ (service.ongoing a)).2.trans (congrArg (!·) (value a k).symm)

theorem writer (k : Nat) :
    ∃j<index a k,Dovetail.written service.source (payload a) (index a k) j (decision a k) ∧
      time service.source (payload a) (index a k) direct j<entry a k ∧
      pin service.source (payload a) (index a k) direct j<2 ∧
      run (board a k) (time service.source (payload a) (index a k) direct j)
        (pin service.source (payload a) (index a k) direct j)=true := by
  rw [decision,sense (marked a k)]
  exact generated (index a k) direct (service.ongoing a)
    (Nat.le_trans (Nat.le_add_right _ _) (service.high _))

theorem late (k : Nat) : k<entry a k := by
  have g : k≤index a k := Nat.le_trans (Nat.le_add_left _ _) (service.high _)
  let c := original service.source (payload a)
  have b : _≤entry a k := (Reader.interval c (service.ongoing a) (index a k)).1
  have t : 2^(3*index a k)≤Resume.group c (index a k) :=
    Nat.le_mul_of_pos_left _ c.positive
  have d : 3*index a k<2^(3*index a k) := Nat.lt_two_pow_self
  omega

theorem stream (k n : Nat) :
    sample (sampleAt a k) (11*(n+1))=
      update (sample (sampleAt a k) (11*n)) (fresh (sampleAt a k) n) :=
  (marked a k).loop n

theorem halt (cut : Nat) : (∃k≥cut,decision a k=true) ↔ Two.CM.Terminates a.1 a.2 := by
  constructor
  · rintro ⟨k,_,h⟩
    rw [value] at h
    exact (Reader.Jobs.reports a).mp ⟨_,h⟩
  intro h
  obtain ⟨k,e⟩ := Reader.Jobs.permanent a h
  exact ⟨cut+k,by omega,by rw [value];exact e _ (by omega)⟩

theorem eventually (g : Two.CM.Terminates a.1 a.2) :
    ∃k,∀n≥k,decision a n=true := by
  obtain ⟨k,e⟩ := Reader.Jobs.permanent a g
  exact ⟨k,fun n l => by rw [value];exact e _ (by omega)⟩

end Pulse

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Feed
