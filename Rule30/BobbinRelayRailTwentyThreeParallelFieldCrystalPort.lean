import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalPath
import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalTransfer
import Rule30.BobbinRelayRailTwentyThreeParallelFieldOffset

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The entry cable consumes Q in groups of four. One extra pulse
selects the earlier phase at the end, retaining the group count.
A complete group has 48 trits before and after conversion.
-/

namespace Field.Crystal
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}
def entry : Nat := 0x1116ffad875a4d571b3b41c3af673c7cef53f795e7de63aea6e2b382de89b97a15650b89cd808f55a89a8090639e415d89233615f11e6de32ab07fb4fceabc9daa842ea3e28f8bc62ea3e2ea3e28f8a3e2f18ba8f8bc62ea3e28
def layer := digits "221202021222201221200212221212222021212212122121"
def face := digits "20020201222121222012201220"
def operand (b : Bool) := if b then history.reverse++face else face
def finish (b : Bool) := layer.take (12-b.toNat)++[warm]
def lead := (Twin.train layer.reverse [] 9).reverse++layer.take 12
def front (b : Bool) := if b then mark 47 else pulse48++mark 0

def source (x : Tape) (n i : Nat) (b : Bool) :=
  Future x n ((stack (4*i+b.toNat)).reverse++face)
def live (x : Tape) (n i : Nat) (b : Bool) := Future x n (film pulse48.reverse i (front b))
def load (s : Tape) := plate 717 entry lead s

variable {b : Bool}

theorem groups (i : Nat) :
    stack (4*i)=Twin.train (stack 4) [] i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ,Nat.add_comm,stack,append_train,Twin.train]
    exact congrArg (stack 4++·) ih

theorem split (h : source x n i b) : Future x n (film (stack 4) i (operand b)) := by
  rw [source,stack,Nat.add_comm,append_train,List.reverse_append,List.append_assoc] at h
  rw [film,←groups]
  cases b <;> exact h

theorem align (i : Nat) (b : Bool) :
    film layer.reverse (i+11) (finish b)=lead++film pulse48.reverse i (front b) := by
  induction i with
  | zero => cases b <;> rfl
  | succ i ih =>
    rw [show i+1+11=1+(i+11) by omega,←film_more,film,ih,
      show (Twin.train layer.reverse [] 1).reverse=layer by rfl,
      ←List.append_assoc,show layer++lead=lead++pulse48 by rfl,List.append_assoc,
      Nat.add_comm i 1,←film_more]
    rfl

theorem forward (hn : 2≤n) (h : source x n i b) (d : drop x n=load s)
    (p : Piece (film (stack 4) i (operand b)) (film layer.reverse (i+11) (finish b)) 717 entry) :
    live (steps x 444) (n+717) i b ∧ drop (steps x 444) (n+717)=s := by
  rw [align] at p
  exact p.clock hn (split h) d

end Field.Crystal

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
