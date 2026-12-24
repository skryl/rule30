import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeCone

/-! All earlier control cells recover by tick 7056. The
passive memory is exactly the answer to the two-gate rewrite.
Every future lower read therefore agrees with the cyclic
controller carrying that answer. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge
open Carrier (ray Agree)

theorem canonical (q : Bool) : nor (!q) false=q := by cases q <;> decide

theorem recovered (a b c d : Bool) (e : Row) (i : Int) (l : 53202<i) (h : i≤58286) :
    ray (four a b c d e) 7056 i=tape low i :=
  (early a b c d e 7056 i (by decide) l (by omega)).trans (Twin.restored a b c d i h)

theorem recordedAt (a b c d : Bool) (e : Row) :
    ray (four a b c d e) 7056 58287=bit a b c d :=
  ((gates a b c d e).2.2.2.2.2).trans (computed a b c d e)

theorem joins (a b c d : Bool) (e f : Row) :
    Agree 58287 (ray (four a b c d e) 7056)
      (ray (pins (!(bit a b c d)) false f) 7056) := by
  let u := !(bit a b c d)
  rw [←sameInitial]
  have shared : Agree 53202 (four a b c d e) (four false false u false f) := by
    intro i l
    rw [four,four,if_pos l,if_pos l]
  intro i r
  by_cases z : i≤53202
  · exact shared.after 7056 _ z
  by_cases v : i=58287
  · subst i
    rw [recordedAt,recordedAt]
    exact (show ∀q : Bool,q=bit false false (!q) false by decide) _
  exact (recovered a b c d e i (by omega) (by omega)).trans
    (recovered false false u false f i (by omega) (by omega)).symm

theorem lowerAt (a b c d : Bool) (e f : Row) (t : Nat) (l : 7056≤t) :
    Agree 58287 (ray (four a b c d e) t)
      (ray (pins (!(bit a b c d)) false f) t) :=
  remain (i:=58287) (joins a b c d e f) l

theorem phase (a b c d : Bool) (e f : Row) (t : Nat) (l : 7056≤t) :
    ray (four a b c d e) t 58287=(ray (pins true true f) t 58287 ^^ bit a b c d) := by
  rw [lowerAt a b c d e f t l _ (by decide),Live.raw _ _ _ _ (by omega),canonical]

theorem allTicks (a b c d : Bool) (e f : Row) (t : Nat) (l : 7056≤t) :
    let x := four a b c d e
    ray x t 58287=(ray (pins true true f) t 58287 ^^ ray x 2544 58287) := by
  dsimp only
  rw [computed,phase _ _ _ _ _ f t l]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge
