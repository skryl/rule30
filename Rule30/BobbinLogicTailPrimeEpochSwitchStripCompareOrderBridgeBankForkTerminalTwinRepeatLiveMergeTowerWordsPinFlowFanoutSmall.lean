import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowFanoutSignal

/-! A literal example on blank exteriors. The fixed ones
are at 0, 1 and 4, and the only input is at 8. The same
nine-site seed supports arbitrarily large recurring families. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Fanout
open Carrier (ray Agree)
open Clock (Returns)

def seed (b : Bool) : Nat := if b then 275 else 19

def patch (b : Bool) := tape (seed b)

theorem one (b : Bool) : patch b 8=b := by cases b <;> decide

theorem other (i : Int) (z : i≠8) : patch false i=patch true i := by
  by_cases h : i≤7
  · have e : word (seed false) 0 8=word (seed true) 0 8 := by decide
    have d := Fork.same e i (by omega)
    simpa [ray,Rule30.run,patch] using d
  have u (b : Bool) : patch b i=false := by
    rw [patch,tape,if_neg (by omega)]
    have v : seed b<2^9 := by cases b <;> decide
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [u,u]

theorem blank (b : Bool) (i : Int) (h : i<0 ∨ 8<i) : patch b i=false := by
  rw [patch,tape]
  split
  · rfl
  have v : seed b<2^9 := by cases b <;> decide
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem smallCycle (b : Bool) : Returns (patch b) 8 0 4 := by
  have e : word (seed b) (0+4) 9=word (seed b) 0 9 := by cases b <;> decide
  exact Fork.returns e

theorem periodic (b : Bool) (t : Nat) :
    ray (patch b) t 8=ray (patch b) (t%4) 8 := by
  have g := ((smallCycle b).later (Nat.zero_le (t%4))).times (t/4) 8 (Int.le_refl _)
  rwa [Nat.mod_add_div] at g

theorem clock : Coupled (patch false) (patch true) 8 0 1 := by
  have v : ∀t : Fin 4,ray (patch false) t.val 8≠ray (patch true) t.val 8 ∧
      ray (patch false) ((t.val+2)%4) 8=(!ray (patch false) t.val 8) := by decide +kernel
  have f : Agree (8-1) (patch false) (patch true) := fun i h => other i (by omega)
  refine ⟨⟨?_,?_⟩,fun t _ => f.after t⟩
  · intro t _
    rw [periodic false,periodic true]
    exact (v ⟨t%4,by omega⟩).1
  intro t _
  rw [periodic false (t+2*1),periodic false t,
    show (t+2*1)%4=(t%4+2)%4 by omega]
  exact (v ⟨t%4,by omega⟩).2

theorem unlimited (r a : Nat) : copiesBit patch 8 8 r a :=
  transmit clock other r a

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Fanout
