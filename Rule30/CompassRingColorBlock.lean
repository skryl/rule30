import Rule30.CompassRingColor

/-!
A colour block per input bit, with one bit of lookahead.
Block lengths are 2 on zero, 1 on 10, 3 on 11, and 2 on a final one.
The dependence on the position is through its residue modulo three.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ring.Peak.Color
open Pulse (Word)
open Queue.Filter (Machine)

variable {S : Type} (m : Machine S Nat)

def locus (j : Nat) (w : Word) (a : Nat) := scale j*(16*body w+a)
def lamp (j : Nat) (h : Option Bool) (a : Nat) := scale (j%3)*(16*headCode h+a)%13

def offsets (b : Bool) (h : Option Bool) : List Nat :=
  match b,h with
  | false,none => [11,12]
  | false,some false => [13,14]
  | false,some true => [7,8]
  | true,none => [13,14]
  | true,some false => [15]
  | true,some true => [9,10,12]

def block (j : Nat) (b : Bool) (h : Option Bool) :=
  (offsets b h).map (lamp j h)

theorem lit (j : Nat) (w : Word) (a : Nat) :
    locus j w a%13=lamp j w.head? a := by
  rw [locus,lamp,Nat.mul_mod,rotating,
    show (16*body w+a)%13=(16*headCode w.head?+a)%13 by rw [←reduced];omega,←Nat.mul_mod]

theorem gapSmall (w : Word) {k a n : Nat} (h : k<4) (e : a=2^k*(2*n+1)) :
    gap (16*body w+a)=2^k := by
  have t : level (16*body w+a)=k := by
    have z := (shape w).1
    refine Gray.selected (m:=2^(3-k)*body w+n) ?_
    rw [Nat.sub_add_cancel (by omega),e]
    have l : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
    rcases l with p|p|p|p <;> rw [p] <;> omega
  rw [gap,t]

theorem bridge (j : Nat) (w : Word) (v : Option S) {k a n : Nat}
    (h : k<4) (e : a=2^k*(2*n+1)) :
    raises m (locus j w a) v ↔
      raises m (locus j w (a+2^k)) (shift m v (lamp j w.head? a)) := by
  have z := (shape w).1
  rw [tick,lit,locus,factorScale j (by omega),gapSmall w h e,←Nat.mul_add,
    Nat.add_assoc,locus]

theorem high (j : Nat) (w : Word) : locus j w 16=launch (j+1) w := by
  rw [locus,launch,stepScale,Nat.mul_assoc,Nat.mul_succ 16]

theorem low (j : Nat) (b : Bool) (w : Word) :
    launch j (b::w)=locus j w (digit b w.head?+1) := by
  rw [launch,body,locus,Nat.add_comm (digit b w.head?),Nat.add_assoc]

theorem piece (j : Nat) (b : Bool) (w : Word) (v : Option S) :
    raises m (launch j (b::w)) v ↔
    raises m (launch (j+1) w) (m.read v (block j b w.head?)) := by
  rw [low,←high]
  generalize g : w.head?=o
  have step (k n a : Nat) (h : k<4) (e : a=2^k*(2*n+1)) (x : Option S) :
      raises m (locus j w a) x ↔
      raises m (locus j w (a+2^k)) (shift m x (lamp j o a)) := by
    rw [←g];exact bridge m j w x h e
  cases b <;> cases o
  · exact (step 0 5 11 (by decide) (by decide) v).trans
      (step 2 1 12 (by decide) (by decide) _)
  · next o =>
    cases o
    · exact (step 0 6 13 (by decide) (by decide) v).trans
        (step 1 3 14 (by decide) (by decide) _)
    · exact (step 0 3 7 (by decide) (by decide) v).trans
        (step 3 0 8 (by decide) (by decide) _)
  · exact (step 0 6 13 (by decide) (by decide) v).trans
      (step 1 3 14 (by decide) (by decide) _)
  · next o =>
    cases o
    · exact step 0 7 15 (by decide) (by decide) v
    · exact (step 0 4 9 (by decide) (by decide) v).trans
        ((step 1 2 10 (by decide) (by decide) _).trans
          (step 2 1 12 (by decide) (by decide) _))

end Rule30.Rotor.Front.Pair.Compass.Ring.Peak.Color
