import Rule30.TrackAriaGeometry

namespace Rule30.TrackAria
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.B75
open Meter (Schedule good)
open TrackDuet (Film Dates blockTime Ongoing)
set_option Elab.async false
set_option maxHeartbeats 550000
open TrackDuet (offset mismatch Tail find found base shift site ray read)

def clip (Y : Dates) (k : Nat) := fun i => Y (min i k)

variable {Y L : Dates} {k t E : Nat} (v : Regular Y) (b : ∀i,i≤k → L i=Y i)

theorem deferred {i z : Nat} (a : Edge i z t) : beginAt z+3*blockTime<t := by
  rcases a with rfl|rfl|rfl <;>
    simp only [reset,flight,drift,beginAt,S,ratio,blockTime] <;> omega

include v in
theorem monotone {i j : Nat} (l : i≤j) : beginAt (Y i)≤beginAt (Y j) := by
  apply Nat.mul_le_mul_left
  induction l with
  | refl => exact Nat.le_refl _
  | @step j _ ih => exact Nat.le_trans (by omega : Y i≤8*Y j) (v.grow j)

theorem disabled {i : Nat} (a : t≤beginAt (Y i)+3*blockTime) : input Y i t=false := by
  rw [Bool.eq_false_iff,ne_eq,issued]
  rintro ⟨j,w,e⟩
  rw [Strike.date,point _ _ w] at e
  have := deferred (eitherDate i (Y i) j)
  omega

include b v in
theorem causal (a : t≤beginAt (Y k)+3*blockTime) :
    receive (clip L k) t=receive Y t := by
  have f : (fun i => input (clip L k) i t)=(fun i => input Y i t) := by
    funext i
    rcases Nat.le_total i k with y|y
    · simp only [input,clip,Nat.min_eq_left y,b i y]
    have d := monotone v y
    have e : clip L k i=Y k := (congrArg L (Nat.min_eq_right y)).trans (b k (Nat.le_refl _))
    rw [disabled (Y:=clip L k) (i:=i) (by rw [e];exact a),
      disabled (Y:=Y) (i:=i) (by omega)]
  unfold receive;rw [f]

include b v in
theorem saved (x : Row) (a : t≤beginAt (Y k)+3*blockTime) :
    movie x (clip L k) t=movie x Y t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [movie,ih (by omega),causal v b (show t≤_ by omega)]

include b v in
theorem safeRead (x : Row) (E : Nat) (s : 3*period k≤beginAt (Y k)) :
    read (camera x (clip L k)) E (period k) (beginAt (L k))=
      read (camera x Y) E (period k) (beginAt (Y k)) := by
  rw [b k (Nat.le_refl _)]
  apply TrackDuet.onTime s
  intro t a
  unfold camera
  rw [saved v b x a]

end Rule30.TrackAria
