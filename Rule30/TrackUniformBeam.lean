import Rule30.TrackUniformReceiver
import Rule30.DoubleRelayBobbinTrackQuietBeamRun

namespace Rule30.TrackUniform
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line cursor)
open ForwardLoom.Spur
open Latch (table)
open TrackTriplet (init first moment arm samples stream rest arrival pulses)
open TrackChime (adjust)
open TrackOrigin (board literal)
open Walker (Hands)
set_option Elab.async false

variable {P w u v : Word} {i j k d m n : Nat} {b : Bool} {H : Prop}

/-- The physical visit dates admit an independent expression in
terms of the current live tape. The observer does not need this tape. -/
theorem stamp (h : Latch.Emitter P w H) (i : Nat) :
    first w+moment P w i+retry i=2^(3*i)*(body (rest P w i)+144) := by
  have f : first w + (arm P w i).elapsed=launch (3*i) (rest P w i) :=
    (Walker.follows (table P) (init w) i (h.ongoing i)).1
  rw [TrackTriplet.moment,←Nat.add_assoc,f,formula,TrackClock.headSkip,delay,
    Nat.mul_add,Nat.mul_add _ _ 144]
  omega

theorem openTime (h : Latch.Emitter P w H) (i : Nat) :
    2^(3*i+1) ∣ first w+moment P w i+retry i := by
  refine ⟨body (rest P w i)/2+72,?_⟩
  rw [stamp h,Nat.pow_succ,Nat.mul_assoc]
  have := twice (rest P w i)
  exact congrArg (Nat.mul (2^(3*i))) (by omega)

theorem margin (P w : Word) (i : Nat) : 3*i+5 < offset P w i := by
  have h := ((gate P w).e.bounds ((gate P w).i+(3*i+1))).1
  change 4+(3*i+1)<offset P w i at h
  omega

theorem actual (h : Latch.Emitter P w H) (i : Nat) :
    Ruler.frame (row P w) (tick P w i) =
      (gate P w).stream (first w+moment P w i+retry i) := by
  rw [row,TrackOrigin.literalRow,date h,(gate P w).fromSeed]
  rfl

theorem corridor (h : Latch.Emitter P w H) (i : Nat) :
    Quiet.Beam (row P w) (tick P w i) (pin P w i) (bit P w i) (3*i+3) := by
  refine ⟨rfl,?_⟩
  intro a l r
  have t := margin P w i
  rw [pin,tap] at l r
  obtain ⟨n,z⟩ := openTime h i
  have b := (gate P w).periodic 0 (3*i+1) n (a-↑(tick P w i)) (by rw [tap];omega)
  rw [Nat.zero_add,←z,←actual h,Ruler.frame,Int.sub_add_cancel] at b
  rw [b,(gate P w).fromSeed,Nat.mul_zero,Nat.zero_add,Ruler.frame]
  apply ((gate P w).e.start.after 1).2
  rw [show (gate P w).e.site=0 from rfl]
  omega

theorem emitted (h : Latch.Emitter P w H) (e : 4*n+8≤3*i+3) :
    Quiet.Beam.Train (row P w) (tick P w i) (pin P w i) n ↔ bit P w i=true :=
  (corridor h i).train n e

theorem causal (h : Latch.Emitter P w H) (e : 4*n+8≤3*i+3) :
    Quiet.Beam.Train (Quiet.Beam.veto (row P w) (tick P w i) (pin P w i))
        0 (pin P w i) n ↔
      ¬Quiet.Beam.Train (row P w) (tick P w i) (pin P w i) n :=
  (corridor h i).causal n e

end Rule30.TrackUniform
