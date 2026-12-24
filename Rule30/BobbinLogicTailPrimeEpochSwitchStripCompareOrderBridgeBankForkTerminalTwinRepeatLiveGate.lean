import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveLoop

/-! The initial hold is long enough for an independent pair
of literal bits to compute the stored NOR. The first gate and
all subsequent pulses share the very same initial row. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live
open Carrier (ray Agree)

theorem before (c d : Bool) : Agree 58272 (input false false c d) (tape low) := by
  have g : word (code false false c d) 0 58273=word low 0 58273 := by
    cases c <;> cases d <;> decide +kernel
  intro i l
  have f := same g i l
  rw [physical _ 0,physical _ 0,evolve,evolve] at f
  exact f

theorem first (c d : Bool) (e : Row) (t : Nat) (l : t≤32) :
    interior (ray (pins c d e) t) (ray (input false false c d) t) := by
  apply step (k:=58287)
  · intro i a b
    rw [pins,if_neg (by omega),if_pos b]
  intro u h
  have g := (start c d e) u (by unfold span;omega)
  have r := before c d
  rw [g,shape,if_pos (by omega),port,port,
    plainHold.after _ _ (by decide),plainHold.after _ _ (by decide),
    r.after _ 58271 (by decide),r.after _ 58272 (by decide)]

theorem initialGate (c d : Bool) (e : Row) :
    ray (pins c d e) 3 58287=nor c d :=
  (first c d e 3 (by decide) _ (by decide) (by decide)).trans (prepared false false c d).east

theorem launch (c d : Bool) (e : Row) :
    loaded (ray (pins c d e) 32) (nor c d) := by
  have p : Agree 58287 (ray (input false false c d) 32)
      (ray (tape (ref (nor c d))) 32) := by
    rw [show 32=3+29 by decide,Carrier.add,Carrier.add]
    exact (aligned c d).after 29
  intro i l h
  have a : i.toNat<dest (nor c d) := by have := range (nor c d);omega
  have g := sample (nor c d) 2 _ a
  rw [Int.toNat_of_nonneg (by omega : 0≤i)] at g
  exact (first c d e 32 (by decide) _ l h).trans ((p i h).trans g)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live
