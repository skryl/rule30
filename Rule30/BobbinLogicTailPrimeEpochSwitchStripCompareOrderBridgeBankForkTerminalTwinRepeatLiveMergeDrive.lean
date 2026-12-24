import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeJoin

/-! Every full visit from index one onward has the same
release, addressing and physical target behavior as the live
switch, using the computed remote answer as its bit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge
open Carrier (ray Agree)

variable (a b c d : Bool) (e : Row) (n : Nat)

theorem late (p : 0<n) : 7056≤span*n := by rw [duration];omega

theorem current (p : 0<n) : present (board (four a b c d e) n) (turn n) := by
  have g := lowerAt a b c d e e _ (late n p)
  intro t h
  unfold board
  rw [port,g.after t _ (by decide),g.after t _ (by decide)]
  exact Live.current _ _ _ _ t h

theorem released (p : 0<n) :
    loaded (release (four a b c d e) n) (stored (bit a b c d) n) := by
  have g := lowerAt a b c d e e (span*n+32) (by have := late n p;omega)
  have f := every (!(bit a b c d)) false e n
  rw [canonical] at f
  intro i l r
  exact (g _ r).trans (f i l r)

theorem ready :
    loaded (board (four a b c d e) (n+1)) (stored (bit a b c d) n) := by
  have g := lowerAt a b c d e e _ (late (n+1) (by omega))
  have f := Live.ready (!(bit a b c d)) false e n
  rw [canonical] at f
  intro i l r
  exact (g _ r).trans (f i l r)

theorem valid (p : 0<n) :
    Valid (release (four a b c d e) n) (stored (bit a b c d) n) 0 := by
  have f := released a b c d e n p
  rw [release_eq] at f ⊢
  exact dwell (current _ _ _ _ _ _ p) f

theorem address (p : 0<n) :
    selectAt (four a b c d e) n (dest (stored (bit a b c d) n)) :=
  firstFlip (valid _ _ _ _ _ _ p)

theorem target (p : 0<n) :
    staged (board (four a b c d e) (n+1)) (stored (bit a b c d) n) := by
  have h := ready a b c d e n
  have w := valid a b c d e n p
  rw [release_eq] at w
  intro i l r
  by_cases z : i≤58287
  · exact h i l z
  have g := readAt w i.toNat 16 (by omega) (by omega) (by decide)
  rw [←Carrier.add] at g
  have f := g.trans (sample _ 1 _ (by omega))
  rw [Int.toNat_of_nonneg (by omega : 0≤i)] at f
  rw [again]
  exact f

theorem contact (p : 0<n) (w : turn (n+1)=true) :
    instruction (board (four a b c d e) (n+1)) (stored (bit a b c d) n) := by
  have h := current a b c d e (n+1) (by omega)
  rw [w] at h
  exact Live.contact (target _ _ _ _ _ _ p) h

theorem retained (p : 0<n) (w : turn (n+1)=false) :
    let x := four a b c d e
    let j := dest (stored (bit a b c d) n)
    board x (n+2) j=board x (n+1) j := by
  have h := current a b c d e (n+1) (by omega)
  rw [w] at h
  dsimp only
  rw [again _ (n+1)]
  exact preserved (target _ _ _ _ _ _ p) h

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge
