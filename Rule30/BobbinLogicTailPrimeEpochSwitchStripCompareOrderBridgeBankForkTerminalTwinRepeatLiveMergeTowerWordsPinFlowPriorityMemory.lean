import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLogic

/-! The event also changes the dependency of the physical
register forever. Opposite old bits stay opposite up to that
event and the entire prefix through ray 8 agrees thereafter. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority
open Carrier (ray Agree)

variable {w : Tape} {k t : Nat} {b : Bool} (y : Row)

theorem common (w : Tape) : Agree 7 (prepare false w y) (prepare true w y) := by
  intro i h
  rw [prepare,prepare]
  split
  · rfl
  rw [west _ _ _ (by omega),west _ _ _ (by omega),Fanout.other _ (by omega)]

theorem preserved (e : First w k b) (l : t<4*k+5) :
    ray (prepare false w y) t 8≠ray (prepare true w y) t 8 := by
  rw [held (launch e false y) (by unfold arrival;omega),
    held (launch e true y) (by unfold arrival;omega)]
  exact Fanout.clock.different _ (Nat.zero_le _)

theorem erased (e : First w k b) (l : 4*k+5≤t) :
    Agree 8 (ray (prepare false w y) t) (ray (prepare true w y) t) := by
  have s : Agree 8 (ray (prepare false w y) (4*k+5)) (ray (prepare true w y) (4*k+5)) := by
    intro i h
    by_cases f : i=8
    · subst i
      rw [(first false y e).2.1,(first true y e).2.1]
    exact (common y w).after _ _ (by omega)
  have g := s.after (t-(4*k+5))
  rwa [←Carrier.add,←Carrier.add,Nat.add_sub_of_le l] at g

theorem survives (g : ∀i : Nat,w i=none) (t : Nat) :
    ray (prepare false w y) t 8≠ray (prepare true w y) t 8 := by
  rw [empty _ g,empty _ g,(west _ _).after _ _ (by decide),(west _ _).after _ _ (by decide)]
  exact Fanout.clock.different _ (Nat.zero_le _)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority
