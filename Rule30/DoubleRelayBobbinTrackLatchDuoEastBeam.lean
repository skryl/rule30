import Rule30.DoubleRelayBobbinTrackLatchDuoEastPhase
import Rule30.DoubleRelayBobbinTrackQuietBeamRun

/-! The literal clock exposes a growing quiet corridor at every
copy. A single inversion at the original strobe changes every
subsequent copy and the resulting trains of physical 0110 words. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open ForwardLoom.Spur
set_option Elab.async false

variable {P v : Word} {H : Prop} {i n : Nat}

theorem stamp (h : Emitter P v H) (i : Nat) :
    opening P v i=2^(3*i)*(Queue.body (expanded P v i)+4) := by
  rw [opening,TrackOrigin.agrees _ _ (live h i),(Walker.follows _ _ _ (live h i)).1,
    Queue.formula,TrackClock.headSkip,Nat.mul_add,Nat.mul_one,Nat.mul_add _ _ 4,expanded]
  omega

theorem openTime (h : Emitter P v H) (i k : Nat) :
    2^(3*i+1)∣opening P v i+2^(3*i+2)*(7*k) := by
  rw [stamp h i]
  apply Nat.dvd_add
  · refine ⟨Queue.body (expanded P v i)/2+2,?_⟩
    rw [Nat.pow_succ,Nat.mul_assoc]
    have := Queue.twice (expanded P v i)
    exact congrArg (Nat.mul (2^(3*i))) (by omega)
  exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow _ (by omega)) _

theorem corridor (h : Emitter P v H) (i k : Nat) :
    Quiet.Beam (row P v) (date P v i k) (site P v i k) (samples P v true i) (3*i+3) := by
  refine ⟨physical h i k,?_⟩
  intro a l r
  have m := (radius P v i).1
  rw [site,tap] at l r
  obtain ⟨n,z⟩ := openTime h i k
  have b := (gate P v).periodic 0 (3*i+1) n (a-↑(date P v i k)) (by rw [tap];omega)
  rw [Nat.zero_add,←z,←frame,Ruler.frame,Int.sub_add_cancel] at b
  rw [b,(gate P v).fromSeed,Nat.mul_zero,Nat.zero_add,Ruler.frame]
  apply ((gate P v).e.start.after 1).2
  rw [show (gate P v).e.site=0 from rfl]
  omega

theorem train (h : Emitter P v H) (k : Nat) (l : 4*n+8≤3*i+3) :
    Quiet.Beam.Train (row P v) (date P v i k) (site P v i k) n ↔
      samples P v true i=true :=
  (corridor h i k).train n l

def invert (P v : Word) (i : Nat) :=
  Quiet.Beam.veto (row P v) (tick P v i) (site P v i 0)

theorem single (P v : Word) (i : Nat) :
    Rightmost (invert P v i) (run (row P v) (tick P v i)) (site P v i 0) := by
  exact ⟨by simp [invert,Quiet.Beam.veto],
    fun j l => by simp [invert,Quiet.Beam.veto,Int.ne_of_gt l]⟩

theorem changed (h : Emitter P v H) (i k : Nat) :
    Quiet.Beam (invert P v i) (delay P v i k) (site P v i k)
      (!samples P v true i) (3*i+3) := by
  have a := (single P v i).after (delay P v i k)
  rw [←run_add,←date,show site P v i 0+↑(delay P v i k)=site P v i k by
    simp only [site,date,delay,Nat.mul_zero,Nat.add_zero,Int.natCast_add,Int.add_assoc]] at a
  constructor
  · rw [←physical h i k]
    exact Bool.eq_not_of_ne a.1
  intro j l r
  exact (a.2 j l).trans ((corridor h i k).2 j l r)

theorem toggled (h : Emitter P v H) (k : Nat) (l : 4*n+8≤3*i+3) :
    Quiet.Beam.Train (invert P v i) (delay P v i k) (site P v i k) n ↔
      ¬Quiet.Beam.Train (row P v) (date P v i k) (site P v i k) n := by
  rw [(changed h i k).train n l,train h k l]
  simp

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East
