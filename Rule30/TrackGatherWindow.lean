import Rule30.TrackGatherProbe

/-! The calibrated probe really is inside command k on both
branches, before the common receiver aperture. -/
namespace Rule30.TrackGather
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal hiding start
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track hiding address
open TrackBeacon (Word tip queue)
set_option Elab.async false
set_option maxRecDepth 5500
open TrackSync (Good payload table size index address pin start duration)

open TrackReturn (Batch floorTime jump depth)
open TrackSync (origin period message words)

open Unison (elapsed)
variable {h : Nat} (v : Batch h) (b : Bool)

theorem bounds (q : Clock) (h : Nat) :
    0<lag q (address h) ∧ lag q (address h)<2^address h+2^(address h+1) := by
  have p := Nat.pow_le_pow_right (show 0<2 by decide) (TrackSync.large h)
  unfold lag
  split <;> omega

theorem span :
    elapsed table (Weave.input (v.word b)) (index h)<event v b ∧
    event v b<elapsed table (Weave.input (v.word b)) (index h+1) := by
  have l := bounds (panel v) h
  rw [event]
  refine ⟨Nat.lt_add_of_pos_right l.1,?_⟩
  apply Nat.lt_of_add_lt_add_left (n:=start (v.word b))
  rw [←Nat.add_assoc,start,Unison.absolute,Unison.absolute]
  obtain ⟨u,e⟩ := List.head?_eq_some_iff.mp (v.allowed b).reached
  change Queue.launch (address h) (queue payload (v.word b) (index h))+lag (panel v) (address h)<
    Queue.launch (3*(index h+1)) (queue payload (v.word b) (index h+1))
  change queue payload (v.word b) (index h)=_ at e
  rw [TrackBeacon.step e,e,show 3*(index h+1)=address h+3 by unfold address;omega,Queue.added,
    ←Queue.pop (address h) (!b) u]
  cases b
  · have s := Nat.pow_le_pow_right (n:=2) (by decide)
      (show address h+1≤Queue.limit (address h+3) u by unfold Queue.limit;omega)
    have t := Nat.le_mul_of_pos_right (2^Queue.limit (address h+3) u) (TrackSync.active h)
    simp only [Bool.not_false,Queue.skip,↓reduceIte]
    omega
  simp only [Bool.not_true,Queue.skip,Bool.false_eq_true,↓reduceIte]
  omega

private theorem sizes (b : Bool) : Queue.body (words b)+4<2^159 := by
  cases b <;> decide +kernel

theorem before (m : Nat) : event v b<floorTime h m := by
  have l := (bounds (panel v) h).2
  have a := v.total b
  have x : duration h (v.word b)=elapsed table (Weave.input (v.word b)) (index h)+2^address h :=
    (v.allowed b).time
  have p := Nat.mul_lt_mul_of_pos_left (sizes b) (Nat.two_pow_pos (address h))
  rw [TrackSync.constant,Nat.mul_add] at a
  rw [Nat.mul_add] at p
  rw [event,floorTime,pin,Nat.mul_add,show 2^(address h+1+1)*2^157=2^address h*2^159 by
    rw [←Nat.pow_add,←Nat.pow_add]]
  rw [Nat.pow_succ] at l
  omega

end Rule30.TrackGather
