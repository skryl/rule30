import Rule30.ForwardLoomSpark

/-! Each slot uses two bits in a common age. Increasing the
horizon preserves all sites and values already selected. -/
namespace Rule30.ForwardLoom.Spark
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue (launch)

variable (c : Clock) (f : Rule)

def choice (i a : Nat) :=
  let t := a+launch (3*i) [false]
  turn (bit c i t) (bit c i (t+unit i)) (f i false) (f i true)

def shift : Nat → Nat
  | 0 => 0
  | i+1 => let a := shift i; a+unit i*choice c f i a

theorem fresh (i : Nat) (b : Bool) :
    bit c i (shift c f (i+1)+launch (3*i) [b])=f i b := by
  let a := shift c f i
  let m := choice c f i a
  let t := a+launch (3*i) [false]
  have z : m<4 ∧ bit c i (t+unit i*m)=f i false ∧
      bit c i (t+unit i*m+unit i)=f i true := advance c i t _ _
  change bit c i (a+unit i*m+launch (3*i) [b])=_
  cases b
  · rw [Nat.add_right_comm];exact z.2.1
  rw [(dates i).1,←Nat.add_assoc,Nat.add_right_comm a]
  exact z.2.2

theorem small (i : Nat) : shift c f i<2^(3*i) := by
  induction i with
  | zero => unfold shift;decide
  | succ i ih =>
    have h : choice c f i (shift c f i)<4 :=
      (advance c i _ (f i false) (f i true)).1
    have g := Nat.mul_le_mul_left (unit i) (Nat.le_of_lt_succ h)
    rw [shift,show 3*(i+1)=3*i+3 by omega,Nat.pow_add]
    rw [unit,Nat.pow_succ] at g
    unfold unit
    rw [Nat.pow_succ]
    omega

theorem stable (n m j : Nat) (l : n≤m) (h : j<3*n+1)
    (r : Int) (p : c.tap j≤r) (u : Nat) :
    c.row (shift c f m+u) r=c.row (shift c f n+u) r := by
  induction m with
  | zero => rw [show n=0 by omega]
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le l with a|a
    · rw [shift]
      rw [Nat.add_right_comm,unit,c.periodic _ _ _ _ (Int.lt_of_lt_of_le
        (c.decreasing (by omega : j<3*m+1)) p)]
      exact ih (by omega)
    rw [a]

theorem all (n i : Nat) (l : i<n) (b : Bool) :
    bit c i (shift c f n+launch (3*i) [b])=f i b :=
  (stable c f (i+1) n (rank i) l (by unfold rank;omega) _ (Int.le_refl _) _).trans
    (fresh c f i b)

end Rule30.ForwardLoom.Spark
