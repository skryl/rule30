import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwin

/-! The outlet selects a terminal by its current phase and the
restored western prefix. All farther initial data are free. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin
open Carrier (ray Agree)
open Clock (Root Tap)
set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 10000

def low : Nat := twin_candidate% 0

def high : Nat := twin_candidate% 1

def ref (q : Bool) := if q then high else low

def dest (q : Bool) := if q then 229338 else 87867

theorem accepted : ∀q : Bool,strip (ref q) 58287 (dest q)=true := by decide +kernel

theorem samePrefix (q : Bool) : Agree 58286 (tape low) (tape (ref q)) := by
  have e : word low 0 58287=word (ref q) 0 58287 := by cases q <;> decide +kernel
  intro j l
  simpa [ray,Rule30.run] using same e j l

theorem targetBit (q : Bool) : tape (ref q) 58287=q := by cases q <;> decide +kernel

theorem sample (q : Bool) (t : Nat) (k : Nat) (l : k<dest q) :
    ray (tape (ref q)) (16*t) k=tape (ref q) k := by
  have g := period (verify _ _ _ (accepted q)) k t 0 l
  simpa [ray,Rule30.run] using g

theorem current {x : Row} (a : Root x) (n : Nat)
    (h : Agree 58286 (ray x (16*n)) (tape low)) :
    Tap x 16 (dest (ray x (16*n) 58287)) := by
  let q := ray x (16*n) 58287
  have e : Agree 58287 (ray x (16*n)) (tape (ref q)) := by
    intro j l
    by_cases z : j=58287
    · subst j;exact (targetBit q).symm
    exact (h _ (by omega)).trans (samePrefix q _ (by omega))
  refine selects a ⟨16*n,?_⟩ (accepted q)
  intro j l
  rw [e j l]
  by_cases z : j<0
  · rw [physical,tape,tape,if_pos z,if_pos z]
  have f : j.toNat<dest q := by unfold dest;split <;> omega
  exact (show ray (tape (ref q)) (16*n) j=tape (ref q) j by
    simpa [Int.toNat_of_nonneg (by omega : 0≤j)] using sample q n _ f).symm

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin
