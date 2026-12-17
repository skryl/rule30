import Rule30.CounterSpreadGate

/-!
An earlier permanent discrepancy makes the gate region of every
sufficiently remote clock digit perform genuinely different writes.
This includes a single physical change to an earlier generated digit.
-/
namespace Rule30.CounterSpread
open Carrier Clock Counter

variable {x y : Row} {i : Int} {s t p j : Nat}

def Opposite (x y : Row) (i : Int) (s : Nat) :=
  ∀ r : Nat, s≤r → ray x r i ≠ ray y r i

def duration (i : Int) (p j : Nat) := 8*(max ((j:Int)-2-i).toNat (p+1))

theorem spreads (a : Opposite x y i s) (h : Tap x p j) (l : i≤(j:Int)-2)
    (r : s≤t) (u : (j-1)*p≤t) :
    ∃ v : Nat, t≤v ∧ v<t+duration i p j ∧ Change x y j v := by
  apply Classical.byContradiction
  intro e
  let d := max ((j:Int)-2-i).toNat (p+1)
  obtain ⟨v,b,_,c,f,g⟩ := three (x:=x) (y:=y) (t:=t) (j:=j) (d:=d)
    (fun w m n k => e ⟨_,m,n,k⟩)
  have z := flatPair h (t:=v) (by omega) (by unfold d; omega) c f g
  apply a v (by omega)
  apply backward i ((j:Int)-2-i).toNat
  intro k m n
  rw [show i+↑((j:Int)-2-i).toNat=j-2 by omega,show (j:Int)-2+1=j-1 by omega]
  exact z k m (by unfold d;omega)

theorem distant {n : Nat} (a : Opposite one y i s) (l : i≤(tap n:Int)-2)
    (r : s≤t) (u : ready n ≤ t) :
    ∃ v : Nat, t≤v ∧ v<t+duration i (2^n) (tap n) ∧ Change one y (tap n) v :=
  spreads a (clock n) l r u

theorem edited (n : Nat) (r : ready n≤s) :
    Opposite (ray one s) (Channel.flipAt (ray one s) (tap n)) (tap n) 0 :=
  fun t _ => RawCounter.flip_digit r t

theorem later (h : Tap x p j) (s : Nat) : Tap (ray x s) p j := by
  refine ⟨h.pos,h.le,?_,?_,?_⟩
  · unfold Returns
    rw [←Carrier.add,←Carrier.add,←Nat.add_assoc]
    exact h.prior.later (by omega)
  · unfold Returns
    rw [←Carrier.add,←Carrier.add,←Nat.add_assoc]
    exact h.cycle.later (by omega)
  intro t l
  rw [←Carrier.add,←Carrier.add,←Nat.add_assoc]
  exact h.flip _ (by omega)

theorem clearance {n m : Nat} (l : n<m) : (tap n:Int) ≤ (tap m:Int)-2 := by
  have e := increasing l
  have d : (tap n:Int) ≠ (tap m:Int)-1 := by
    intro z
    have f := (clock n).flip (ready n+ready m) (by unfold ready;omega)
    have u : ready m ≤ ready n+ready m := Nat.le_add_left _ _
    rw [z,(clock m).guard (Nat.le_trans u (Nat.le_add_right _ (2^n))),
      (clock m).guard u] at f
    contradiction
  omega

theorem controls (n m : Nat) (l : n<m)
    (a : ready n≤s) (u : ready m ≤ t) :
    let z := ray one s
    ∃ v : Nat, t≤v ∧ v<t+duration (tap n) (2^m) (tap m) ∧
      Change z (Channel.flipAt z (tap n)) (tap m) v := by
  exact spreads (edited n a) (later (clock m) s) (clearance l) (by omega) u

end Rule30.CounterSpread
