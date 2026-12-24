import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalPins
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTiming

/-! Every actual branch agrees with its reference up through
the chosen guard on one common schedule. The branch can be
selected entirely by the two observed outlet bits. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal
open Carrier (ray Agree)

def visit (r : Nat) := 16*(45115+r)

variable {x : Row}

theorem shortRead (a : Ready x) (b : first x=false)
    (k r u : Nat) (l : k<527724) :
    ray x (u+visit r) k=ray (tape early) u k :=
  read (verify _ _ _ earlyCheck) (through x _ 482609 3 a.lower (b.trans firstSignal.symm))
    (by decide) k (45115+r) u l (by omega)

theorem midRead (a : Ready x) (b : first x=true) (c : second x=false)
    (k r u : Nat) (l : k<634886) :
    ray x (u+visit r) k=ray (tape middle) u k :=
  read (verify _ _ _ middleCheck)
    (through x _ 603583 8 (a.upper b) (c.trans secondLow.symm))
    (by decide) k (45115+r) u l (by omega)

theorem longRead (a : Ready x) (b : first x=true) (c : second x=true)
    (k r u : Nat) (l : k<645655) :
    ray x (u+visit r) k=ray (tape late) u k := by
  have d : Agree 603582 (ray x 8) (ray (tape late) 8) :=
    fun r h => (a.upper b _ h).trans (agree _ h)
  exact read (verify _ _ _ lateCheck)
    (through x _ 603583 8 d (c.trans secondHigh.symm)) (by decide) k (45115+r) u l (by omega)

theorem laterRead (a : Ready x) (b : first x=true)
    (k r u : Nat) (l : k<603583) :
    ray x (u+visit r) k=ray (tape middle) u k := by
  have e : Agree (↑(603582:Nat)) (ray x 8) (ray (tape middle) 8) := a.upper b
  have f := remain e (show 8≤u+visit r by unfold visit;omega)
  exact (f _ (by omega)).trans (period (verify _ _ _ middleCheck) k (45115+r) u (by omega))

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal
