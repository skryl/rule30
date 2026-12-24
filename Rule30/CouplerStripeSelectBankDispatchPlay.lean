import Rule30.CouplerStripeSelectBankDispatchPulse
import Rule30.CouplerStripeSelectBankDispatchCycle

/-! The earlier outputs are an arbitrary finite word, then
the last tap emits the actual program result. All event dates are
common to both choices of input pin, including every repetition. -/
namespace Rule30.WriteChain.Select.Bank.Dispatch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Gate (Op)
open Rule30.WriteChain.Bank.Degree (Word)
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed tap)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (slot)

attribute [local irreducible] Carrier.ray Cascade.index Cascade.leave delay adjustment encode
attribute [local irreducible] Select.Bank.lag atLoad build digits

def start (xs : List Op) (n k : Nat) :=
  atLoad xs n+trigger (atLoad xs n) n+interval (n+1)*k

def emits (xs : List Op) (n : Nat) (v : Word) (k i : Nat) :=
  let s := atLoad xs n
  s+delay s (trigger s n) (digits xs n v) i+interval (n+1)*k

def output (xs : List Op) (n : Nat) (v : Word) (z : Bool) :=
  slot v n (Gate.follow xs z)

theorem phase (xs : List Op) (n k : Nat) :
    atLoad xs n+31≤start xs n k ∧ start xs n k%4=3 := by
  obtain ⟨_,a,_,p⟩ := schedule (atLoad xs n) n
  exact ⟨by unfold start;omega,Cascade.phaseMany _ _ p⟩

theorem play (xs : List Op) (n : Nat) (v : Word) (z : Bool) (b : 2≤n) (k : Nat) :
    let x := build xs n v z
    let s := atLoad xs n
    let t := start xs n k
    Cascade.Start x s t ∧
      ∀i,i≤n → Cascade.leave x s t i=emits xs n v k i ∧
        Cascade.command x s t i=output xs n v z i ∧
        Relay.Fire x (tap i) (emits xs n v k i) (output xs n v z i) := by
  have h := initial xs n v z
  have f := loaded h b
  obtain ⟨l,p⟩ := phase xs n k
  refine ⟨Cascade.root f l p,?_⟩
  intro i a
  obtain ⟨u,c⟩ := persists h b a (schedule _ _).1 k
  obtain ⟨_,d,e⟩ := starts xs n v z b
  have y : Cascade.command (build xs n v z) (atLoad xs n) (start xs n k) i=output xs n v z i := by
    rw [start,c,output,slot]
    by_cases g : i<n
    · rw [if_pos g,d i g]
    rw [if_neg g,show i=n by omega]
    exact e
  refine ⟨u,y,?_⟩
  have j := Cascade.emitsAt f (start xs n k) i
  rw [position h a,y,start,u] at j
  exact j

end Rule30.WriteChain.Select.Bank.Dispatch
