import Rule30.CouplerStripeSelectBankVoteEastBitPhase

/-! The two literal western cells form a reusable state.
K always flips. R flips exactly when the eastern input is high.
The next source uses this updated state on the same trajectory. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Bit
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Dial

def before (b : Bool) (n : Nat) := span b*n
def view (x : Row) (b : Bool) (n : Nat) := right x (before b n)
def key (x : Row) (b : Bool) (n : Nat) := view x b n (-18)
def data (x : Row) (b : Bool) (n : Nat) := view x b n (-19)

variable {x : Row} {b : Bool}

theorem returned (h : State x b) :
    State (right x (span b)) b ∧ right x (span b) (-18)=(!x (-18)) ∧
      right x (span b) (-19)=(x (-19) ^^ b) := by
  refine ⟨fun i l => (h.after _ i l).trans (upper b i l),?_,
    mask h (flipped b).2 (zero b).2⟩
  rw [bit18 h,(flipped b).1,Bool.true_xor]

theorem base (x : Row) (b : Bool) : view x b 0=x := by
  rw [view,before,Nat.mul_zero,Switch.Register.start]

theorem nextView (x : Row) (b : Bool) (n : Nat) :
    view x b (n+1)=right (view x b n) (span b) := by
  rw [view,view,before,before,Nat.mul_succ,Switch.Register.add]

theorem state (h : State x b) (n : Nat) : State (view x b n) b := by
  induction n with
  | zero => rwa [base]
  | succ n ih => rw [nextView];exact (returned ih).1

theorem transition (h : State x b) (n : Nat) :
    key x b (n+1)=(!key x b n) ∧ data x b (n+1)=(data x b n ^^ b) := by
  rw [key,data,nextView]
  exact (returned (state h n)).2

theorem memory (h : State x b) (n : Nat) :
    key x b n=Depth.bit (x (-18)) n ∧ data x b n=(x (-19) ^^ (b && Depth.odd n)) := by
  induction n with
  | zero => simp [key,data,base,Depth.bit,Depth.odd]
  | succ n ih =>
    rw [(transition h n).1,(transition h n).2,ih.1,ih.2,Depth.nextBit]
    have e : Depth.odd (n+1)=(!Depth.odd n) := by
      unfold Depth.odd
      by_cases l : n%2=1
      · rw [decide_eq_true l,decide_eq_false (by omega)];rfl
      rw [decide_eq_false l,decide_eq_true (by omega)]
      rfl
    rw [e]
    exact ⟨rfl,(show ∀v b q : Bool,(v ^^ (b && q) ^^ b)=(v ^^ (b && !q)) by decide) _ _ _⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Bit
