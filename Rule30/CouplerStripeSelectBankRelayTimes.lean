import Rule30.CouplerStripeSelectBankRelayTable

/-! The finite timing rules for the first two transfers. Tick zero
here is the low rank's pulse. An event at index i means 01 one
tick after i and two copies of the new command after two. -/
namespace Rule30.WriteChain.Select.Bank.Relay
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxHeartbeats 12000000
open Rule30.WriteChain.Bank.ClockLoad (Three)

def waitOne (a : Bool) : Nat := if a then 4 else 2

def waitTwo (a b : Bool) : Nat := if a != b then 2 else if a then 5 else 3

def first (a : Bool) := 44+waitOne a

def receive (a : Bool) := first a+107002

def second (a b : Bool) := receive a+waitTwo a b

def carry (a b : Bool) := !(a ^^ b)

def old (a b c : Bool) := !c ^^ (a && b)

def answer (a b c : Bool) := c ^^ (a || b)

def Profile (f : Nat → State) (a b c : Bool) :=
  ((f 0).1.1 ^^ (f 1).1.1)=true ∧ (f 0).2.1=true ∧ (f 1).1=(a,b,c) ∧
  (f 44).1.2.1=(!b) ∧ ((f 44).1.2.1 ^^ (f 45).1.2.1)=a ∧
  (f 44).2.2.1=false ∧ (f (first a-1)).2.2.1=true ∧
  (∀d : Fin 4,d.val+1<waitOne a → (f (44+d.val)).2.2.1=false) ∧
  (f (first a)).1.2.1=carry a b ∧
  (f (receive a)).1.2.2=old a b c ∧
  ((f (receive a)).1.2.2 ^^ (f (receive a+1)).1.2.2)=carry a b ∧
  (f (receive a)).2.2.2=false ∧ (f (second a b-1)).2.2.2=true ∧
  (∀d : Fin 5,d.val+1<waitTwo a b → (f (receive a+d.val)).2.2.2=false) ∧
  (f (second a b)).1.2.2=answer a b c

theorem bounds (a b : Bool) :
    2≤waitOne a ∧ waitOne a≤4 ∧ 2≤waitTwo a b ∧ waitTwo a b≤5 := by
  decide +revert +kernel

theorem exactProfile (a b c : Bool) :
    Profile (fun n => sampleAt (a,b,c) (31+n)) a b c := by
  unfold Profile
  decide +revert +kernel

end Rule30.WriteChain.Select.Bank.Relay
