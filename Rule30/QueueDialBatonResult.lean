import Rule30.QueueDialBatonTransfer

/-! The affine visit comes from Drum.arrival, including the initial marked blank. Every fifth eligible visit can use the same physical connection in one orbit. -/
namespace Rule30.Penta.Dial.Baton
open Rule30.Two.Feedback
open Five (Live Held packet act eval)
open Five.Dwell (profile)
open HiddenTile.Ivy.Fifo (Word)
open Print (stepBy pulse)
open Rail (Slot Frame Pair dual)
open Cord (Ready)
set_option maxRecDepth 5200
set_option maxHeartbeats 260000
set_option Elab.async false
variable {x y : Row} {s r a : Digit} {b : Bool} {u v w : Word} {P A B : Tape}
open Routing Routing.Op
open Control hiding Word Live

def receiver (P D : Tape) (j : Nat) := stride P*Drum.arrival P D j 0

theorem cadence (P D : Tape) (j : Nat) :
    receiver P D j=width P D+stride P*((P.length+3)*j) := by
  rw [receiver,Drum.arrival,Nat.add_zero,Nat.mul_add,width]

theorem twoUses (a b : Pair) :
    (Drum.logic a (Drum.swap b))[3]?=some b.1 ∧
    (Drum.logic a (Drum.swap b))[5]?=some b.2 := by
  exact ⟨rfl,rfl⟩

theorem affineTransfer (P A B : Tape) (b : Bool) (s₀ : entering P A=state b) (h : settled P B)
    (l : stride P*((P.length+3)*(A.length+1))%5=0) :
    let D := A++0::B
    let j := A.length+1
    let x := board P D
    let t := stride P*j+123
    let k := stride P*Drum.arrival P D j 0
    Rail.band x t=Rail.frame (some (state b)) ∧
    late x t=dual b ∧ socket x k=dual b ∧ editedPair x t k=dual (!b) := by
  intro D j x t k
  refine ⟨(trueSource P A B).2.trans (by rw [s₀]),?_⟩
  have e : k=width P D+stride P*((P.length+3)*j) := cadence P D j
  rw [e]
  exact transfer P A B b s₀ h _ l

def leader (b : Bool) : Tape := if b then [0,0,0,0] else [1,1,0,0]
def input (n : Nat) (b : Bool) := leader b++List.replicate n 0

theorem neutral (P : Tape) (k : Nat) : settled P (List.replicate k 0) := by
  apply settledNeutral
  intro r l
  rw [(List.mem_replicate.mp l).2];decide

theorem leaderPhase (P : Tape) (b : Bool) : entering P (leader b)=state b := by
  cases b <;> simp only [entering,leader,if_true,Bool.false_eq_true,if_false,Cord.input,
    List.map_cons,List.map_nil,Rail.head,Five.compose,Rail.phase] <;> rfl

theorem length (n : Nat) (b : Bool) : (input n b).length=n+4 := by
  rw [input,List.length_append,List.length_replicate,show (leader b).length=4 by cases b <;> rfl,Nat.add_comm]

theorem branch (P : Tape) (n : Nat) (b : Bool) : entering P (input n b)=state b := by
  rw [input,entering,join,Five.compose,neutral P n]
  exact leaderPhase P b

theorem trainAt (P : Tape) (n q : Nat) (l : 5*q<n) (b : Bool) :
    let D := input n b
    let j := 5*(q+1)
    let x := board P D
    let t := stride P*j+123
    let k := stride P*Drum.arrival P D j 0
    Rail.band x t=Rail.frame (some (state b)) ∧
    late x t=dual b ∧ socket x k=dual b ∧ editedPair x t k=dual (!b) := by
  have g : (input (5*q) b).length+1=5*(q+1) := by rw [length];omega
  have e : input (5*q) b++0::List.replicate (n-5*q-1) 0=input n b := by
    rw [input,input,List.append_assoc,←List.replicate_succ,List.replicate_append_replicate,
      show 5*q+(n-5*q-1+1)=n by omega]
  have a := affineTransfer P _ _ b (branch P (5*q) b) (neutral P (n-5*q-1)) (by
    rw [g,←Nat.mul_assoc,←Nat.mul_assoc, Nat.mul_comm _ 5,Nat.mul_assoc]
    omega)
  dsimp only at a
  rw [g,e] at a
  exact a

theorem dates (P : Tape) (n j : Nat) (b : Bool) :
    Drum.arrival P (input n b) j 0=n+5+(3+P.length)*j := by
  rw [Drum.arrival,length,Nat.add_zero,Nat.add_comm P.length 3]

end Rule30.Penta.Dial.Baton
