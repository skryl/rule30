import Rule30.CouplerStripeSpliceHeader
import Rule30.CouplerStripeSpliceProgram

/-! The live suffix is read from the row at the instant of the
write. All its cells enter the second countdown. -/
namespace Rule30.WriteChain.Splice
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def gather (x : Row) (a : Int) : Nat → Word
  | 0 => []
  | n+1 => x a::gather x (a+1) n

def Ended (x : Row) (a : Int) : Prop := x a=true ∧ ∀i>a,x i=false

theorem gatherSize (x : Row) (a : Int) (n : Nat) : (gather x a n).length=n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [gather,List.length_cons,ih]

private theorem exactTail {x : Row} {a : Int} {n : Nat} (h : Ended x (a+↑n)) (j : Nat) :
    x (a+↑j)=atBit (gather x a n++[true]) j := by
  induction n generalizing a j with
  | zero =>
    cases j with
    | zero => exact h.1
    | succ j => exact h.2 _ (by omega)
  | succ n ih =>
    cases j with
    | zero => rw [Int.natCast_zero,Int.add_zero];rfl
    | succ j =>
      rw [show a+↑(j+1:Nat)=a+1+↑j by omega]
      exact ih (a:=a+1) (by rw [show a+1+↑n=a+↑(n+1:Nat) by omega];exact h) j

theorem loaded {m n : Nat} {x : Row} {b : Bool}
    (w : Near x (seed (arm m false [])) (↑(pin m)-1))
    (d : x (pin m)=b) (h : Ended x (↑(pin m)+1+↑n)) :
    x=seed (arm m b (gather x (↑(pin m)+1) n)) := by
  funext i
  by_cases a : i≤0
  · rw [w i (by unfold pin;omega),seed,seed,if_pos a,if_pos a]
  by_cases l : i<↑(pin m)
  · rw [w i (by omega),seed,seed,if_neg a,if_neg a,split,split]
    exact before _ _ _ (by unfold pin at l;omega)
  rw [seed,if_neg a,split]
  by_cases e : i=↑(pin m)
  · rw [e,d,show (↑(pin m)-1:Int).toNat=(header m).length+0 by unfold pin;omega,after]
    rfl
  let j := (i-↑(pin m)-1).toNat
  rw [show (i-1).toNat=(header m).length+(j+1) by unfold j;unfold pin at *;omega,after,atBit]
  exact (congrArg x (show i=↑(pin m)+1+↑j by unfold j;omega)).trans (exactTail h j)

theorem Ended.future {x : Row} {a : Int} (h : Ended x a) (u : Nat) :
    Ended (run x u) (a+↑u) := by
  induction u with
  | zero => simpa [run] using h
  | succ u ih =>
    rw [run,show a+↑(u+1:Nat)=a+↑u+1 by omega]
    constructor
    · rw [step,Int.add_sub_cancel,ih.1,ih.2 _ (by omega),ih.2 _ (by omega)]
      rfl
    intro i l
    rw [step,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]
    rfl

end Rule30.WriteChain.Splice
