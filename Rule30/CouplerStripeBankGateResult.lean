import Rule30.CouplerStripeBankGateTransfer
import Rule30.CouplerStripeBankGateCompute

/-! The three cells are independent. On one clock phase the highest cell carries NAND when Q is low. Half a cycle later it carries AND. Different answers reach every higher controller. -/
namespace Rule30.WriteChain.Bank.Gate
open Carrier (Agree ray background)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open ForkCheck
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

theorem reads (q r s : Bool) (k : Nat) :
    ray (pins q r s) (310016+32*k) 30=q ∧
    ray (pins q r s) (310016+32*k) 118=(!q || r) ∧
    ray (pins q r s) (310016+32*k) 214124=(r && (q ^^ s)) ∧
    ray (pins q r s) (310000+32*k) 214124=(!(r && (q ^^ s))) :=
  output ((setup (verified _ _)).1 _) _

theorem nand (r s : Bool) (k : Nat) :
    ray (pins false r s) (310000+32*k) 214124=(!(r && s)) := by
  rw [(reads false r s k).2.2.2,Bool.false_xor]

theorem afterLoss (u : Nat) (l : 310000≤u) :
    (∀s,Agree 118 (ray (pins false false s) u) (ray (pins false true s) u)) ∧
    Agree 214124 (ray (pins false false false) u) (ray (pins false false true) u) ∧
    Fork.Address (pins false true false) (pins false true true) u 214124 :=
  controls verified false l

theorem selectedWrites (q r s a b c : Bool) (d : (r && (q ^^ s))≠(b && (a ^^ c)))
    (m : Nat) (v : 2≤m) :
    Quartet.Signal.Separates (pins q r s) (pins a b c) launch launch m :=
  transmit (verified q r) (verified a b) d m v

theorem far (q : Bool) (m : Nat) (v : 2≤m) :
    Quartet.Signal.Separates (pins q true false) (pins q true true) launch launch m :=
  selectedWrites _ _ _ _ _ _ (by cases q <;> decide) m v

theorem clocked (q r s : Bool) (t : Nat) (l : 310000≤t) :
    ClockLoad.law (t%4) (ray (pins q r s) t) := running (verified q r) s t l

end Rule30.WriteChain.Bank.Gate
