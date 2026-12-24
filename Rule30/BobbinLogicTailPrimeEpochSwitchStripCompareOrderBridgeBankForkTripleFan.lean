import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleCommands
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseArcPlan

/-! A second encoding of the four Q=0 programs. It uses a short
time shift of one row so all higher clock addresses and schedules
will be shared. Direct comparisons tie it to the independent pins
at both lower departure and third-register contact. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan
open Carrier (ray Agree)
open Phase.Arc (rows delay)
set_option maxRecDepth 1800
set_option maxHeartbeats 1200000

def base := device false false false

def layout (r s : Bool) := rows base 4 r s

def bits (r s : Bool) := evolve (program false false false) (delay 4 r s)

theorem packed (r s : Bool) : layout r s=tape (bits r s) := by
  rw [layout,rows,base,device,physical]
  rfl

theorem finite (r s : Bool) (i : Int) (l : i<0 ∨ 37<i) : layout r s i=false := by
  rw [packed,tape]
  split
  · rfl
  have h : bits r s<2^38 := by cases r <;> cases s <;> decide +kernel
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem root (r s : Bool) : Clock.Root (layout r s) :=
  ⟨fun i l => finite _ _ _ (Or.inl l),by rw [packed];cases r <;> cases s <;> decide +kernel⟩

theorem early (r s : Bool) (u : Nat) (l : 40≤u) :
    Agree 32 (ray (layout r s) u) (ray (device false r s) u) := by
  have g : word (bits r s) 40 33=word (program false r s) 40 33 := by
    cases r <;> cases s <;> decide +kernel
  rw [packed]
  exact common (same g) l

private theorem comparison : ∀r s : Bool,
    word (bits r s) 522 404=word (program false r s) 522 404 := by decide +kernel

theorem late (r s : Bool) (u : Nat) (l : 522≤u) :
    Agree 403 (ray (layout r s) u) (ray (device false r s) u) := by
  rw [packed]
  exact common (same (comparison r s)) l

theorem stores (r : Bool) (u : Nat) (l : 522≤u) :
    Address (layout r false) (layout r true) u 400 := by
  have z : settle false r≤522 := by cases r <;> decide
  have g := upper false r u (Nat.le_trans z l)
  have f := late r false u l
  have a := late r true u l
  refine ⟨fun i b => (f _ (by omega)).trans ((g.1 _ b).trans (a _ (by omega)).symm),?_⟩
  rw [f _ (by decide),a _ (by decide)]
  exact g.2

theorem routes (a b : Bool) (u : Nat) (l : 40≤u) :
    Address (layout false a) (layout true b) u 29 := by
  have g := location false a b u (by omega)
  have f := early false a u l
  have m := early true b u l
  rw [address,if_neg (by decide : ¬ false=true)] at g
  refine ⟨fun i p => (f _ (by omega)).trans ((g.1 _ p).trans (m _ (by omega)).symm),?_⟩
  rw [f _ (by decide),m _ (by decide)]
  exact g.2

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan
