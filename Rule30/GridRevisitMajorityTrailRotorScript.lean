import Rule30.GridRevisitMajorityTrailRotorFeedback

/-!
Any mix of push and live comparison commands. Repeating checks against zero gives a pulse at every iteration precisely when the initial word was 010.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage Field.Pair.BoundaryPulse
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Trail
variable {x y s : Tape} {n i j k : Nat} {a b c : Carry} {u v w : Trace}

open Field.Pair.Prime
open Field.Pair.Trio (Panel)
variable {r : Word} {z : Bool}


namespace Rotor
variable {p : Field.Pair.Bits} {q : Triple}
set_option maxHeartbeats 40000000
set_option maxRecDepth 14000


inductive Command where
  | plain (z : Bool)
  | check (z : Bool)
  deriving DecidableEq, Repr

namespace Command

def code : Command → List Tile
  | .plain z => stage z
  | .check z => feedback z

def debit : Command → Nat
  | .plain _ => 11
  | .check _ => 28

def bit : Command → Bool
  | .plain z | .check z => z

def change : Command → Triple → Triple
  | .plain z,q => next q z
  | .check z,q => revise q z

def gain : Command → Triple → Nat
  | .plain _,_ => 0
  | .check _,q => (guard q).toNat

def assemble (c : Command) (s : Tape) := tape c.code (reserve c.debit s)

theorem execute (c : Command) (hn : 2≤n) (h : Present x n i q)
    (d : drop x n=c.assemble s) :
    Present (steps x (12*c.debit)) (n+span c.code) (i+c.gain q) (c.change q) ∧
      drop (steps x (12*c.debit)) (n+span c.code)=s := by
  cases c with
  | plain z => rw [code,width];exact shift hn h d
  | check z => rw [code,feedback_width];exact refresh hn h d

theorem span_code (c : Command) : 198≤span c.code ∧ span c.code≤500 := by
  cases c with
  | plain z => rw [code,width];decide
  | check z => rw [code,feedback_width];decide

end Command

def build : List Command → Tape → Tape
  | [],s => s
  | c::v,s => c.assemble (build v s)

def layout : List Command → List Tile
  | [] => []
  | c::v => c.code ++ layout v

def chargeOf : List Command → Nat
  | [] => 0
  | c::v => c.debit+chargeOf v

def pulses : Triple → List Command → Nat
  | _,[] => 0
  | q,c::v => c.gain q+pulses (c.change q) v

def stateAfter : Triple → List Command → Triple
  | q,[] => q
  | q,c::v => stateAfter (c.change q) v

variable {v : List Command}

theorem execute (hn : 2≤n) (h : Present x n i q) (d : drop x n=build v s) :
    let y:=steps x (12*chargeOf v)
    let m:=n+span (layout v)
    Present y m (i+pulses q v) (stateAfter q v) ∧ drop y m=s := by
  induction v generalizing x n i q with
  | nil => exact ⟨h,d⟩
  | cons c v t =>
    obtain ⟨g,r⟩ := c.execute hn h d
    have b := t (by omega) g r
    dsimp only at b ⊢
    rw [chargeOf,Nat.mul_add,steps_add,layout,span_append,←Nat.add_assoc n,pulses,
      ←Nat.add_assoc i,stateAfter]
    exact b

def holds : Nat → List Command
  | 0 => []
  | j+1 => .check false :: holds j

theorem amplified (q : Triple) (k : Nat) :
    pulses q (holds k)=k*(guard q).toNat ∧ guard (stateAfter q (holds k))=guard q := by
  induction k generalizing q with
  | zero => simp [holds,pulses,stateAfter]
  | succ k t =>
    rw [holds,pulses,stateAfter,Command.gain,Command.change,(t _).1,(t _).2,rearm]
    simp [Nat.succ_mul,Nat.add_comm]

end Rotor
end Trail

end Rule30.Grid.Revisit.Majority
