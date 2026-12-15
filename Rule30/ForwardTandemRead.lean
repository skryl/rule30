import Rule30.ForwardTandemRecord

/-!
The main cursor is one front unit beyond a true launch. The
next strict record gives a one if its gap is 1 modulo seven.
A gap of 2 requests another record. Its residue is 1 for a
zero and 4 for an empty tape. The arriving cursor is already
at the next opening for the surviving word.
-/
namespace Rule30.ForwardTandem
open Rotor.Front.Pair.Compass
open Queue (launch limit body)
open Pulse (Word)
open CTS (Program)

inductive Read (L : Film) (a : Cursor) : Option Bool → Cursor → Prop
  | one {b} : Hop L a b 1 → Read L a (some true) b
  | zero {b c} : Hop L a b 2 → Hop L b c 1 → Read L a (some false) c
  | empty {b c} : Hop L a b 2 → Hop L b c 4 → Read L a none c

def opening (n : Nat) (w : Word) := launch (3*n) w+2^(3*n)
def terminal (k : Nat) := 2^(k+3)

variable {L : Film} {p : Program} {a b c : Cursor} {x y : Option Bool}
variable {n : Nat} {w : Word}

theorem Read.unique (f : Read L a x b) (g : Read L a y c) : x=y ∧ b=c := by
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

theorem residue (n k : Nat) : 2^(3*n+k)%7=2^k%7 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,show 3*n+3+k=3*n+k+3 by omega,Nat.pow_add,show 2^3=8 by decide]
    omega

theorem launchHop (g : Aligned p L a (launch (3*n) w)) :
    ∃ b, Hop L a b 1 ∧ Aligned p L b (opening n w) := by
  have e : launch (3*n) w=2^(3*n)*(2*Queue.signals w+1) := by rw [Queue.formula,Queue.signals,Queue.twice]
  have z := g.hop e
  rw [show 2^(3*n)%7=1 from residue n 0] at z
  exact z

theorem stepOne (g : Aligned p L a (opening n (true::w))) :
    ∃ b, Hop L a b 1 ∧ Aligned p L b (opening (n+1) w) := by
  rw [opening,show 2^(3*n)=Queue.skip (3*n) true from rfl,Queue.pop,←Nat.mul_succ] at g
  exact launchHop g

theorem stepZero (g : Aligned p L a (opening n (false::w))) :
    ∃ b, Hop L a b 2 ∧ Aligned p L b (launch (3*(n+1)) w) := by
  have h := g.hop (Queue.pause (3*n) w)
  have e : opening n (false::w)+2^(3*n+1)=launch (3*(n+1)) w := by
    rw [opening,Nat.add_assoc,Nat.mul_succ]
    exact Queue.pop _ false _
  rw [e,show 2^(3*n+1)%7=2 from residue n 1] at h
  exact h

theorem pop {u : Bool} (g : Aligned p L a (opening n (u::w))) :
    ∃ b, Read L a (some u) b ∧ Aligned p L b (opening (n+1) w) := by
  cases u with
  | true =>
    obtain ⟨b,f,z⟩ := stepOne g
    exact ⟨b,.one f,z⟩
  | false =>
    obtain ⟨b,f,z⟩ := stepZero g
    obtain ⟨c,h,v⟩ := launchHop z
    exact ⟨c,.zero f h,v⟩

theorem vacant (g : Aligned p L a (opening n [])) :
    ∃ b, Read L a none b ∧ Aligned p L b (terminal (3*n)) := by
  rw [opening,Queue.vacant,Queue.repeated] at g
  obtain ⟨b,f,z⟩ := g.power
  obtain ⟨c,h,v⟩ := z.power
  rw [show 2^(3*n+1)%7=2 from residue n 1] at f
  rw [show 2^(3*n+1+1)%7=4 from residue n 2] at h
  exact ⟨c,.empty f h,v⟩

end Rule30.ForwardTandem
