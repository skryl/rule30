import Rule30.CompassCaliperRecord

/-!
The first strict return determines whether the pending token
is positive. A second distinguishes zero from empty. Both
positive and negative reads retain a single lower position.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Caliper
open CTS (Program)
open Queue (panel data body)
open ForwardTandem (opening terminal residue)
open Pulse (Word)

inductive Read (d : Nat) (a : View) : Option Bool → View → Prop
  | one {b} : Record d a b 1 → Read d a (some true) b
  | zero {b c} : Record d a b 2 → Record d b c 1 → Read d a (some false) c
  | empty {b c} : Record d a b 2 → Record d b c 4 → Read d a none c

variable {d n : Nat} {a b c : View} {x y : Option Bool}

theorem Read.unique (f : Read d a x b) (g : Read d a y c) : x=y ∧ b=c := by
  cases f with
  | one h =>
    cases g with
    | one k => exact ⟨rfl,(h.unique k).1⟩
    | zero k _ | empty k _ => have := (h.unique k).2;contradiction
  | zero h i =>
    cases g with
    | one k => have := (h.unique k).2;contradiction
    | zero k l =>
      obtain rfl := (h.unique k).1
      exact ⟨rfl,(i.unique l).1⟩
    | empty k l =>
      obtain rfl := (h.unique k).1
      have := (i.unique l).2
      contradiction
  | empty h i =>
    cases g with
    | one k => have := (h.unique k).2;contradiction
    | zero k l =>
      obtain rfl := (h.unique k).1
      have := (i.unique l).2
      contradiction
    | empty k l =>
      obtain rfl := (h.unique k).1
      exact ⟨rfl,(i.unique l).1⟩

theorem openingRecord (p : Program) (n : Nat) (w : Word) :
    Record (data p).length (deck p (Queue.launch (3*n) w)) (deck p (opening n w)) 1 := by
  have z : Queue.launch (3*n) w=2^(3*n)*(2*(body w/2)+1) := by
    rw [Queue.formula,Queue.twice]
  simpa only [show 2^(3*n)%7=1 from residue n 0] using hop p z

theorem pop (p : Program) (n : Nat) (b : Bool) (w : Word) :
    Read (data p).length (deck p (opening n (b::w))) (some b) (deck p (opening (n+1) w)) := by
  cases b with
  | true =>
    rw [opening,show 2^(3*n)=Queue.skip (3*n) true from rfl,Queue.pop,←Nat.mul_succ]
    exact .one (openingRecord ..)
  | false =>
    have f := hop p (Queue.pause (3*n) w)
    rw [Nat.add_assoc,show 2^(3*n)+2^(3*n+1)=Queue.skip (3*n) false from rfl,
      Queue.pop,←Nat.mul_succ,show 2^(3*n+1)%7=2 from residue n 1] at f
    exact .zero f (openingRecord ..)

theorem vacant (p : Program) (n : Nat) :
    Read (data p).length (deck p (opening n [])) none (deck p (terminal (3*n))) := by
  have d (j : Nat) : Record (data p).length (deck p (2^j)) (deck p (2^(j+1))) (2^j%7) := by
    rw [←Queue.repeated]
    exact hop p (m:=0) (by simp)
  rw [opening,Queue.vacant,Queue.repeated]
  have a := d (3*n+1)
  have b := d (3*n+2)
  rw [show 2^(3*n+1)%7=2 from residue n 1] at a
  rw [show 2^(3*n+2)%7=4 from residue n 2] at b
  exact .empty a b

end Rule30.Rotor.Front.Pair.Compass.Caliper
