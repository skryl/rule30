import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMerge

/-! Before the recurring clock changes the local port, two
NOR gates form an actual remote read and write. No launch or
observation at an intermediate time is used to set up the loop. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge
open Carrier (ray Agree)

def bit (a b c d : Bool) := nor a b && nor c d

theorem lower (a b c d : Bool) : Agree 53202 (input a b c d) (tape low) := by
  intro i l
  rw [Twin.fixed _ _ _ _ i (by omega) (by omega) (by omega) (by omega)]
  exact before _ _ _ (by omega)

theorem sameInitial (c d : Bool) (e : Row) :
    four false false c d e=pins c d e := by
  funext i
  by_cases a : i≤53202
  · rw [four,pins,if_pos a,if_pos (by omega)]
  by_cases b : i≤58272
  · rw [middle _ _ _ _ _ i (by omega) (by omega),pins,if_pos b,
      installed _ (by unfold bottom;rw [duration];omega) b]
    exact before c d i b
  rw [four,pins,if_neg a,if_neg b]

theorem cone (a b c d : Bool) (e : Row) (t : Nat) (i : Int)
    (l : bottom+2*↑t≤i) (r : i≤58287) :
    ray (four a b c d e) t i=ray (input a b c d) t i := by
  induction t generalizing i with
  | zero =>
    simp [ray,Rule30.run]
    by_cases h : i≤53202
    · rw [four,if_pos h,installed _ (by omega) (by omega)]
      exact (lower a b c d i h).symm
    exact middle _ _ _ _ _ _ (by omega) r
  | succ t ih =>
    rw [Carrier.advance,Carrier.advance,ih _ (by omega) (by omega),
      ih _ (by omega) (by omega),ih _ (by omega) (by omega)]

theorem early (a b c d : Bool) (e : Row) (t : Nat) (i : Int)
    (l : t≤7056) (r : 53202<i) (s : i≤58287) :
    ray (four a b c d e) t i=ray (input a b c d) t i :=
  cone a b c d e t i (by unfold bottom;rw [duration];omega) s

theorem gates (a b c d : Bool) (e : Row) :
    let x := four a b c d e
    ray x 1 53204=nor a b ∧ ray x 3 58287=nor c d ∧
    ray x 2541 58287=ray x 3 58287 ∧
    ray x 2542 58287=(b ^^ (a || ray x 3 58287)) ∧
    ray x 2544 58287=(ray x 1 53204 && ray x 3 58287) ∧
    ray x 7056 58287=ray x 2544 58287 := by
  dsimp only
  rw [early _ _ _ _ _ 1 53204 (by decide) (by decide) (by decide),
    early _ _ _ _ _ 3 58287 (by decide) (by decide) (by decide),
    early _ _ _ _ _ 2541 58287 (by decide) (by decide) (by decide),
    early _ _ _ _ _ 2542 58287 (by decide) (by decide) (by decide),
    early _ _ _ _ _ 2544 58287 (by decide) (by decide) (by decide),
    early _ _ _ _ _ 7056 58287 (by decide) (by decide) (by decide)]
  have g := prepared a b c d
  exact ⟨g.west,g.east,old a b c d,(arrive a b c d).2.2,
    (recorded a b c d).1,(gate a b c d).2.2.2⟩

theorem computed (a b c d : Bool) (e : Row) :
    ray (four a b c d e) 2544 58287=bit a b c d := by
  obtain ⟨u,v,_,_,h,_⟩ := gates a b c d e
  rw [h,u,v]
  rfl

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge
