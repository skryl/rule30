import Rule30.CouplerStripeSelectCodeHistory
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowLogicRead

/-! A delayed three-bit record follows an empty interval. The gate at 5, 6 receives it after an arbitrary number of visits. -/
namespace Rule30.WriteChain.Select.Mailbox
open Switch.Register (right Shared Cycle)
open Carrier (ray Agree)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

structure Data where
  c : Bool
  d : Bool
  e : Bool
  deriving DecidableEq

/-- Eastmost site of slot k, in the frame moving east. -/
def front (k : Nat) : Int := -85-16*↑k
def scan (k : Nat) : Nat := 41+8*k
def date (k : Nat) : Nat := scan k+16

/-- The occupied flag is west of all three free bits. -/
def packet (v : Data) : Nat :=
  1+2*v.e.toNat+4*v.d.toNat+8*v.c.toNat

/-- During approach, every step uses a blank pair to the east. -/
def incoming (x : Row) (a b : Bool) (k : Nat) (v : Data) :=
  Match x (front k-3) (packet v) 4 ∧
  ∀i : Int, front k<i → x i=Logic.seed a b i

theorem raw (v : Data) : (packet v).testBit 0=true ∧ (packet v).testBit 1=v.e ∧
    (packet v).testBit 2=v.d ∧ (packet v).testBit 3=v.c := by
  cases v
  decide +revert +kernel

theorem returns (v : Data) : evolve (packet v) 8=packet v := by
  cases v
  decide +revert +kernel

theorem trace (v : Data) (k : Nat) : evolve (packet v) (scan k)=step (packet v) := by
  induction k with
  | zero =>
    cases v
    decide +revert +kernel
  | succ k ih =>
    rw [show scan (k+1)=8+scan k by unfold scan;omega,add,returns,ih]

theorem occupied (v : Data) :
    ¬∀i : Fin 4,(step (packet v)).testBit i.val=false := by
  cases v
  decide +revert +kernel

end Rule30.WriteChain.Select.Mailbox
