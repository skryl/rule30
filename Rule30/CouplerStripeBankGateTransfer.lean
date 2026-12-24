import Rule30.CouplerStripeBankGateSelect
import Rule30.CouplerStripeBankGateInstall

/-! A difference in the Boolean result selects different writes at every higher rank. The rank is shared, but its address may depend on the row. -/
namespace Rule30.WriteChain.Bank.Gate
open Carrier (Agree ray background)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open ForkCheck
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

open Quartet.Signal (Separates)

variable {q r s a b c : Bool}

def launch : Nat := 310016+32*100000

theorem transmit (e : computedPair q r=true) (f : computedPair a b=true)
    (d : answer q r s≠answer a b c) (m : Nat) (v : 2≤m) :
    Separates (pins q r s) (pins a b c) launch launch m := by
  apply send (markedPins _ _ _) (markedPins _ _ _) (by decide) _ m v
  rw [launch,(output ((setup e).1 s) _).2.2.1,(output ((setup f).1 c) _).2.2.1]
  exact d

theorem downstream (e : computedPair q r=true) (f : computedPair a b=true)
    (m : Nat) (v : 2≤m) (u : Nat)
    (l : Quartet.Signal.ready (pins q r s) (pins a b c) launch launch m≤u)
    (g : ∀i,u≤i → i<u+2*span m →
      Quartet.delta (Quartet.Signal.stream (pins q r s) launch m) i=
        Quartet.delta (Quartet.Signal.stream (pins a b c) launch m) i) :
    answer q r s=answer a b c := by
  have h := installation (markedPins q r s) (show 16*214124+1≤launch by decide)
  have k := installation (markedPins a b c) (show 16*214124+1≤launch by decide)
  have z := (Quartet.Signal.recover h k v u l (Or.inr g)).2.1
  rw [launch,(output ((setup e).1 s) _).2.2.1,(output ((setup f).1 c) _).2.2.1] at z
  exact z

theorem running (e : computedPair q r=true) (s : Bool) (t : Nat) (l : 310000≤t) :
    ClockLoad.law (t%4) (ray (pins q r s) t) := by
  have h := (((setup e).1 s).cycle.later l).times 100000
  have g := ClockLoad.everyTick (markedPins q r s) (show 16*214124≤t+32*100000 by omega)
  rw [show (t+32*100000)%4=t%4 by omega] at g
  exact ClockLoad.transport (fun i p => (h i p).symm) g

end Rule30.WriteChain.Bank.Gate
