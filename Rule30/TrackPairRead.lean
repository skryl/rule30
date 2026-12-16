import Rule30.CompassQueueEvent

/-! Two moving photographs, no calibrated tap positions. For an
authentic launch at level j sample after 3 and 7 multiples of 2^j
panel strobes. Starting below the source, the first nonzero pair
is 11 on a high, 01 on a low and 10 on empty. -/
namespace Rule30.TrackPairRead
open Rotor.Front.Pair.Compass
open Queue (Panel body launch)
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2500000

def first (a : Int) (x y : Row) (i : Int) (u v : Bool) : Prop :=
  i<a ∧ (u=true ∨ v=true) ∧ x i=u ∧ y i=v ∧
  ∀k,i<k → k<a → x k=false ∧ y k=false

def code : Option Bool → Bool × Bool
  | some true => (true,true)
  | some false => (false,true)
  | none => (true,false)

def a (q : Panel) (x : Row) (j : Nat) := q.after x (2^j*3)
def b (q : Panel) (x : Row) (j : Nat) := q.after x (2^j*7)

variable {q : Panel} {i j : Nat} {x y : Row}

theorem order (l : q.touch x i) (r : q.touch y j) :
    first q.source x y (q.tap (min i j)) (decide (i≤j)) (decide (j≤i)) := by
  have u := ((q.blank _ _).mp l.1).2
  have v := ((q.blank _ _).mp r.1).2
  have p := q.geometry i
  have s := q.geometry j
  by_cases k : i<j
  · have g := q.decreasing k
    rw [Nat.min_eq_left (by omega),decide_eq_true (by omega),decide_eq_false (by omega)]
    exact ⟨by omega,.inl rfl,l.2,v _ g (by omega),
      fun t d e => ⟨u _ d e,v _ (by omega) e⟩⟩
  by_cases m : j<i
  · have g := q.decreasing m
    rw [Nat.min_eq_right (by omega),decide_eq_false (by omega),decide_eq_true (by omega)]
    exact ⟨by omega,.inr rfl,u _ g (by omega),r.2,
      fun t d e => ⟨u _ (by omega) e,v _ d e⟩⟩
  obtain rfl : i=j := by omega
  rw [Nat.min_self,decide_eq_true (by omega)]
  exact ⟨by omega,.inl rfl,l.2,r.2,fun t d e => ⟨u _ d e,v _ d e⟩⟩

theorem contact (q : Panel) (w : Word) (j d r m : Nat)
    (h : body w+1+d=2^r*(2*m+1)) :
    q.touch (q.after (q.deck j w) (2^j*d)) (j+r) := by
  rw [Queue.Panel.deck,q.clock,Queue.formula,←Nat.mul_add,h,←Nat.mul_assoc,←Nat.pow_add]
  exact q.tagged _ _

theorem answer (q : Panel) (j : Nat) (w : Word) :
    let z := code w.head?
    let r := if w.head?=some true then 1 else 2
    first q.source (a q (q.deck j w) j) (b q (q.deck j w) j) (q.tap (j+r)) z.1 z.2 := by
  cases w with
  | nil =>
    have g := order (contact q [] j 3 2 0 rfl) (contact q [] j 7 3 0 rfl)
    rw [Nat.min_eq_left (by omega),decide_eq_true (by omega),decide_eq_false (by omega)] at g
    exact g
  | cons c w =>
    have u := Queue.twice w
    cases c with
    | false =>
      have g := order (contact q (false::w) j 3 3 (body w/2) (by simp [body];omega))
        (contact q (false::w) j 7 2 (body w+1) (by simp [body];omega))
      rw [Nat.min_eq_right (by omega),decide_eq_false (by omega),decide_eq_true (by omega)] at g
      exact g
    | true =>
      have g := order (contact q (true::w) j 3 1 (2+2*body w) (by simp [body];omega))
        (contact q (true::w) j 7 1 (3+2*body w) (by simp [body];omega))
      rw [Nat.min_self,decide_eq_true (by omega)] at g
      exact g

end Rule30.TrackPairRead
