import Rule30.ForwardLoomBraidChain
import Rule30.Cascade

/-! Run a stream of gates at a moving writer. Coordinates on each row
are physical coordinates minus elapsed time. Each turn is twelve ticks
and sends the writer twenty-two of these coordinates west. -/
namespace Rule30.ForwardLoom.Braid.Shelf
open Routing.Op (LeftEq Pins preserve readied)
open Packet (Has)

structure Tape where
  keys : Nat → Key
  data : Nat → Bool

def Tape.acc (p : Tape) (a : Bool) : Nat → Bool
  | 0 => a
  | k+1 => evaluate (p.keys k) (p.acc a k) (p.data k)
def Tape.op (p : Tape) (k : Nat) := gate (p.keys k) (p.data (k+1))
def Tape.build (p : Tape) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => (p.op n).load (p.build (n+1) k)
def Tape.base (p : Tape) (n : Nat) : Row := fun i =>
  if i<0 then p.build n ((-i).toNat/22+1) i else false

theorem Tape.stable (p : Tape) (n a d : Nat) (j : Int)
    (l : j<0) (u : -j≤22*↑a) (v : -j≤22*↑d) :
    p.build n a j=p.build n d j := by
  induction a generalizing n d j with
  | zero => omega
  | succ a ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [Tape.build,Tape.build]
      have h : Pins (p.build (n+1) a) (22*min a d) (p.build (n+1) d) :=
        fun i z f => ih _ _ _ f (by omega) (by omega)
      apply preserve (certified (p.keys n) (p.data (n+1))) h j _ l
      change -↑(22+22*min a d : Nat)≤j
      omega

theorem Tape.loaded (p : Tape) (n : Nat) :
    LeftEq (p.base n) ((p.op n).load (p.base (n+1))) := by
  intro j l
  rw [Tape.base,if_pos l,Tape.build]
  have h : Pins (p.build (n+1) ((-j).toNat/22))
      (22*((-j).toNat/22)) (p.base (n+1)) := by
    intro a u v
    rw [Tape.base,if_pos v]
    exact p.stable _ _ _ _ v (by omega) (by omega)
  apply preserve (certified (p.keys n) (p.data (n+1))) h j _ l
  change -↑(22+22*((-j).toNat/22) : Nat)≤j
  omega

def pos (n : Nat) : Int := -22*↑n
def east (x : Row) (t : Nat) := view (run x t) t
def Blank (x : Row) := ∀j, 8<j → x j=false

def Tape.row (p : Tape) (a : Bool) : Row := fun j =>
  if j<0 then p.base 0 j else (State.word ⟨a,true,false,p.data 0⟩).testBit j.toNat

structure Live (x : Row) (p : Tape) (a : Bool) (n : Nat) : Prop where
  west : LeftEq (view x (pos n)) (p.base n)
  block : Block (view x (pos n)) ⟨p.acc a n,true,false,p.data n⟩

variable {x y : Row} {p : Tape} {a : Bool} {n : Nat}

theorem east_zero (x : Row) : east x 0=x := by
  funext i
  simp [east,view,run]

theorem east_add (x : Row) (k m : Nat) : east x (k+m)=east (east x k) m := by
  funext i
  rw [east,east,east,run_add,view_run,view,view,view]
  congr 1;omega

theorem Blank.later (h : Blank x) (t : Nat) : Blank (east x t) := by
  intro j l
  have e := Cascade.ahead x 8 h t (8-j) (by omega)
  rw [Cascade.frame,show 8+↑t-(8-j)=↑t+j by omega] at e
  exact e

theorem Tape.blank (p : Tape) (a : Bool) : Blank (p.row a) := by
  intro i u
  rw [Tape.row,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    ((by decide : ∀d b : Bool,State.word ⟨d,true,false,b⟩<2^9) _ _)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem Tape.initial (p : Tape) (a : Bool) : Live (p.row a) p a 0 := by
  have e : view (p.row a) (pos 0)=p.row a := by funext i;simp [pos,view]
  constructor
  · rw [e];exact fun _ l => if_pos l
  rw [e,Tape.acc]
  intro i _
  simp [Tape.row,show ¬((i:Int)<0) by omega]

theorem Live.next (g : Live x p a n) : Live (east x 12) p a (n+1) := by
  have e : view (east x 12) (pos (n+1))=operate (view x (pos n)) := by
    funext i
    rw [operate,view_run,east,view,view,view,view,pos,pos]
    congr 1;omega
  obtain ⟨u,w⟩ := compute (g.west.trans (p.loaded n)) g.block
  exact ⟨e.symm ▸ u,e.symm ▸ w⟩

theorem Live.after (g : Live x p a n) (k : Nat) : Live (east x (12*k)) p a (n+k) := by
  induction k with
  | zero => rw [Nat.mul_zero,east_zero];exact g
  | succ k ih => rw [Nat.mul_succ,east_add];exact ih.next

end Rule30.ForwardLoom.Braid.Shelf
