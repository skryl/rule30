import Rule30.DoubleRelayBobbinTrackRetryWindow

/-! Determine the initial length on the physical row. Each iteration
uses just the two surviving samples from its window. The scan stops
at the first empty head. Neither a tape bound nor a halt date enters
the first sample. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Reader
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

def stride (j : Nat) : Option Bool → Nat
  | none => 2^j*7
  | some b => Queue.skip j b

theorem stride_eq (j : Nat) (w : Word) : stride j w.head?=wait j w := by cases w <;> rfl

variable (s : Plan) (q : Queue.Panel) (x : Row)

def survey : Nat → Nat
  | 0 => 0
  | n+1 =>
    let t := survey n
    t+q.P*stride (3*n) (read q x (3*n) t (s.lag n) (s.lost n))

def mark (n : Nat) := read q x (3*n) (survey s q x n) (s.lag n) (s.lost n)

def count : Nat → Option Nat
  | 0 => if (mark s q x 0).isNone then some 0 else none
  | n+1 =>
    match count n with
    | some i => some i
    | none => if (mark s q x (n+1)).isNone then some (n+1) else none

def cutoff (n : Nat) := finish q (3*n) (survey s q x n) (s.lag n)

theorem survey_order (n : Nat) :
    cutoff s q x n+q.P*(2^(3*(n+1))*s.missed (n+1)) <
      start q (3*(n+1)) (survey s q x (n+1)) (s.lag (n+1)) := by
  have a : survey s q x n≤survey s q x (n+1) := by rw [survey];exact Nat.le_add_right ..
  have b := order q (3*n) _ (s.lag n) _ (s.lag (n+1)) a
    (by rw [Plan.lag];exact Nat.le_add_right ..)
  rw [show s.lag (n+1)-s.lag n=s.missed (n+1) by rw [Plan.lag,Nat.add_sub_cancel_left]] at b
  rw [Nat.mul_succ]
  exact b

variable (w : Word)

theorem surveyed (n : Nat) :
    Ruler.frame (q.deck 0 w) (survey s q (q.deck 0 w) n)=q.deck (3*n) (w.drop n) := by
  induction n with
  | zero => rw [survey,Ruler.origin,Nat.mul_zero,List.drop_zero]
  | succ n ih =>
    rw [survey,Ruler.add,samples,ih,received,stride_eq,Nat.mul_succ,←List.tail_drop]
    exact next_deck ..

theorem marked (n : Nat) :
    mark s q (q.deck 0 w) n=w[n]? := by
  rw [mark,samples,surveyed,received,List.head?_drop]

theorem counted (n : Nat) :
    count s q (q.deck 0 w) n=if w.length≤n then some w.length else none := by
  induction n with
  | zero =>
    rw [count,marked]
    cases w <;> rfl
  | succ n ih =>
    rw [count,ih,marked]
    by_cases a : w.length≤n
    · rw [if_pos a,if_pos (show w.length≤n+1 by omega)]
    rw [if_neg a]
    by_cases b : w.length≤n+1
    · rw [if_pos b,List.getElem?_eq_none b,show w.length=n+1 by omega]
      rfl
    rw [if_neg b,List.getElem?_eq_getElem (by omega)]
    rfl

theorem length_found (n k : Nat) :
    count s q (q.deck 0 w) n=some k ↔ n≥w.length ∧ k=w.length := by
  rw [counted]
  split <;> simp_all [eq_comm] <;> omega

end Rule30.DoubleRelay.Bobbin.Track.Retry.Reader
