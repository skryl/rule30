import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowLogicDrive

/-! The computed signal at tick 33 and the common prefix
below it suffice for every subsequent synchronous visit
after the settling interval, whatever the higher cells. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Logic
open Carrier (ray Agree)

theorem first (a b : Bool) :
    let x := seed a b
    ray x 1 5=(!a) ∧ ray x 1 6=(a || b) ∧ ray x 1 7=(a ^^ b) ∧
      ray x 2 7=(!q a b) := by cases a <;> cases b <;> decide +kernel

theorem through (a b : Bool) (v : Row) (e : Agree 29 v (seed a b)) :
    ready v (q a b) :=
  fun i l => (e.after 33 i l).trans (signal a b i l)

theorem low (a b : Bool) :
    Agree 28 (ray (seed a b) 33) (ray (refRow false) 33) := by
  intro i l
  rw [signal a b _ (by omega)]
  cases q a b
  · rfl
  exact (start i l).symm

theorem enough (x : Row) (h : Agree 28 (ray x 33) (ray (refRow false) 33)) :
    ready x (ray x 33 29) := by
  intro j l
  by_cases e : j=29
  · subst j
    have f (b : Bool) : ray (refRow b) 33 29=b := by rw [packed];cases b <;> decide +kernel
    exact (f _).symm
  rw [h _ (by omega)]
  cases ray x 33 29
  · rfl
  exact start _ (by omega)

theorem fromRead (x : Row) (h : Agree 28 (ray x 33) (ray (refRow false) 33))
    (n : Nat) (i : Fin 13) :
    inputsAt x (3384+4*n) (port i.val) (value (ray x 33 29) n) :=
  controller (enough x h) n i

theorem unrestricted (a b : Bool) (v : Row) (e : Agree 29 v (seed a b))
    (n : Nat) (i : Fin 13) :
    inputsAt v (3384+4*n) (port i.val) (value (q a b) n) :=
  controller (through a b v e) n i

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Logic
