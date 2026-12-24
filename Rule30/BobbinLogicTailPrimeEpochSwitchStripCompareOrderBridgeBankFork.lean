import Rule30.Clock

/-! Finite seeds on two blank exteriors. Encode the bit at initial
site j as bit j of one integer. Evolve entire rows in moving
coordinates without wraparound or boundary truncation. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork
open Carrier (ray Agree)
open Clock (Returns)
open Plan.Packed (ones ones_bit)

def tape (x : Nat) : Row := fun j => if j<0 then false else x.testBit j.toNat

def advance (x : Nat) := (x <<< 2) ^^^ ((x <<< 1) ||| x)

def evolve (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => advance (evolve x t)

theorem shift (x d : Nat) (j : Int) : tape x (j-↑d)=tape (x <<< d) j := by
  rw [tape,tape,Nat.testBit_shiftLeft]
  by_cases a : j<0
  · rw [if_pos a,if_pos (by omega)]
  rw [if_neg a]
  by_cases b : j<↑d
  · simp [show j-(↑d:Int)<0 by omega,show ¬ d≤j.toNat by omega]
  simp [show ¬ j-(↑d:Int)<0 by omega,show d≤j.toNat by omega,
    show (j-↑d).toNat=j.toNat-d by omega]

theorem physical (x t : Nat) : ray (tape x) t=tape (evolve x t) := by
  induction t with
  | zero => funext j;simp [ray,Rule30.run,evolve]
  | succ t ih =>
    funext j
    rw [Carrier.advance,ih,evolve,show j-2=j-↑(2:Nat) by omega,
      show j-1=j-↑(1:Nat) by omega,shift _ 2,shift _ 1]
    simp only [tape,advance,Nat.testBit_xor,Nat.testBit_or]
    split <;> rfl

theorem atRay (x t j : Nat) : ray (tape x) t j=(evolve x t).testBit j := by
  simp [physical,tape]

def word (x t n : Nat) := evolve x t &&& ones n

theorem same {x y t u n : Nat} (e : word x t n=word y u n) :
    Agree (↑n-1) (ray (tape x) t) (ray (tape y) u) := by
  intro j l
  by_cases a : j<0
  · rw [physical,physical,tape,tape,if_pos a,if_pos a]
  have f := congrArg (fun v : Nat => v.testBit j.toNat) e
  simp only [word,Nat.testBit_and,ones_bit,decide_eq_true (by omega : j.toNat<n),
    Bool.and_true] at f
  rw [physical,physical,tape,tape,if_neg a,if_neg a]
  exact f

theorem returns {x t p n : Nat} (e : word x (t+p) n=word x t n) :
    Returns (tape x) (↑n-1) t p := same e

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork
