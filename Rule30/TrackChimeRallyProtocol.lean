import Rule30.TrackChimeRallyAlarm

namespace Rule30.TrackChime.Rally
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Weave (Machine State)

/-! Any finite number of inactive contacts can precede a
single call. All later retry positions are independently selectable.
The appended suffix depends on length only. -/

def retries (v : Word) := v.map fun t => if t then Slot.retry else Slot.off
def line (n : Nat) (v : Word) :=
  List.replicate n Slot.off ++ Slot.call :: retries v

theorem neutral (v : Word) : countCalls (retries v)=0 := by
  induction v with
  | nil => rfl
  | cons t v ih =>
    rw [retries,List.map_cons,countCalls,←retries,ih]
    cases t <;> rfl

theorem protocol (n : Nat) (v : Word) :
    legal (line n v) ∧ signal (line n v)=true ∧ pin (line n v)=101+548*n := by
  unfold legal pin
  induction n with
  | zero =>
    rw [line,List.replicate_zero,List.nil_append,countCalls,neutral]
    exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    rw [show line (n+1) v=.off :: line n v by
      rw [line,line,List.replicate_succ,List.cons_append],countCalls,signal,skips,
      show armed .off=false from rfl,if_neg (by decide),show primary .off=0 from rfl,
      Bool.false_or,Nat.zero_add]
    exact ⟨ih.1,ih.2.1,by omega⟩

theorem inactive (n : Nat) :
    legal (List.replicate n .off) ∧ signal (List.replicate n .off)=false := by
  unfold legal
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [List.replicate_succ,countCalls,signal,show primary .off=0 from rfl,Nat.zero_add,
      show armed .off=false from rfl,Bool.false_or]
    exact ih

theorem length_only (s : List Slot) : clean s=List.replicate s.length .off := by
  induction s with
  | nil => rfl
  | cons k s ih => rw [clean,ih,List.length_cons,List.replicate_succ]

theorem suffix (s t : List Slot) (m : Nat) (l : s.length=t.length) :
    route (base s) m=route (base t) m := by rw [base,base,length_only,length_only,l]

variable (s : List Slot) (m i : Nat)

theorem magnitude : 548*s.length+560<TrackUniform.stepSize U (input s m) i := by
  rw [TrackUniform.stepSize,TrackUniform.period]
  apply Nat.lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  rw [TrackTriplet.ticks]
  apply Nat.lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have z := (TrackUniform.size (input s m)).1
  have p : 548*s.length+560≤(input s m).length := by rw [input,List.length_append,length];omega
  exact Nat.lt_trans (by omega)
    (Nat.lt_two_pow_self (n:=(TrackUniform.pack (input s m)).length+1))

theorem predicts (h : fits s m) (l : legal s) : deadline s<(mount s m).tick i := by
  have := magnitude s m i
  have := (mount s m).interval (source s m h l) i
  have := skipped s
  unfold deadline pin
  omega

end Rule30.TrackChime.Rally
