import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPin

/-! The same two pins which launch the incoming write signals
produce the stored branch bit at tick three. Its complement
and hold cycle selects the ordinary switch windows forever. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin
open Carrier (ray Agree)

variable (o a b : Bool) (y : Row)

theorem source : Agree 58272 (send o a b y) (Live.pins true true y) := by
  intro i l
  rw [send,Live.pins,if_pos l,if_pos l]

theorem current (n : Nat) : present (board (send o a b y) n) (turn n) := by
  have g := (source o a b y).after (span*n)
  intro t h
  unfold board
  rw [port,g.after t _ (by decide),g.after t _ (by decide)]
  exact Live.current _ _ _ _ t h

theorem first (t : Nat) (l : t≤32) :
    interior (ray (send o a b y) t) (ray (start o a b) t) := by
  apply Repeat.step (k:=58287)
  · intro i f g
    rw [send,if_neg (by omega),if_pos g]
  intro u h
  have v := (Live.start true true y) u (by unfold span;omega)
  have m := source o a b y
  have r := rest o a b
  rw [port,m.after _ 58271 (by decide),m.after _ 58272 (by decide)]
  change port (Live.pins true true y) u=_
  rw [v,shape,if_pos (by omega),port,port,
    plainHold.after _ _ (by decide),plainHold.after _ _ (by decide),
    r.after _ 58271 (by decide),r.after _ 58272 (by decide)]

theorem computed : ray (send o a b y) 3 58287=(a && b) :=
  (first o a b y 3 (by decide) _ (by decide) (by decide)).trans (third _ _ _)

theorem launch : Repeat.loaded (ray (send o a b y) 32) (a && b) :=
  fun i l r => (first o a b y 32 (by decide) _ l r).trans (returns o a b _ r)

theorem storedAt (n : Nat) :
    Repeat.loaded (release (send o a b y) n) (stored (a && b) n) := by
  induction n with
  | zero =>
    rw [release,Nat.mul_zero,Nat.zero_add]
    exact launch _ _ _ _
  | succ n ih =>
    rw [release_eq] at ih
    have f := returned (current _ _ _ _ n) ih
    rw [release_eq,Live.next]
    refine Live.reload ?_ (current _ _ _ _ _)
    rw [again]
    exact f

theorem selection (n : Nat) :
    let x := send o a b y
    selectAt x n (dest (stored (ray x 3 58287) n)) := by
  have f := storedAt o a b y n
  rw [release_eq] at f
  dsimp only
  rw [computed]
  unfold selectAt
  rw [release_eq]
  exact firstFlip (dwell (current _ _ _ _ _) f)

theorem control (n : Nat) :
    let x := send o a b y
    board x (n+1) 58287=stored (ray x 3 58287) n := by
  have f := storedAt o a b y n
  rw [release_eq] at f
  dsimp only
  rw [computed,again]
  exact Repeat.read (returned (current _ _ _ _ _) f)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin
