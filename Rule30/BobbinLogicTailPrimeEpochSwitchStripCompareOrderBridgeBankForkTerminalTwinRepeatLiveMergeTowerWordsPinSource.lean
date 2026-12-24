import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinBoard

/-! Work with a single fixed reference. Only the two input
sites and the destination bit itself may change. Every cell
between those positions is identical across the eight trials. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin
open Carrier (ray Agree)

def put (y : Row) (j : Int) (v : Bool) : Row := fun i => if i=j then v else y i

def trial (y : Row) (j : Int) (o a b v : Bool) := send o a b (put y j v)

theorem idle {y : Row} (h : ready y) (o : Bool) : send o false (!o) y=y := by
  funext i
  by_cases r : i≤58287
  · apply Eq.trans _ (h _ r).symm
    rw [send,Live.pins,if_pos r,if_pos r,normal o _ r,reference i r]
  rw [send,if_neg (by omega),if_neg r]

theorem top {y : Row} (h : ready y) (o : Bool) : y (upper o)=o := by
  have a := (pins o false (!o) y).1
  rwa [idle h o,Bool.false_xor] at a

theorem untouched {y : Row} (h : ready y) (o a b : Bool) (i : Int)
    (l : i≠upper o) (r : i≠↑(upper o)-1) : send o a b y i=y i := by
  rw [other o a b y i l r,idle h o]

variable {y : Row} {j : Int}

theorem putLow (y : Row) (j : Int) (v : Bool) : Agree (j-1) (put y j v) y :=
  fun _ l => by rw [put,if_neg (by omega)]

theorem putReady (h : ready y) (r : 58287<j) (v : Bool) : ready (put y j v) := by
  intro i l
  rw [putLow _ _ _ _ (by omega),h _ l,Live.pins,Live.pins,if_pos l,if_pos l]

theorem literalTarget (r : 58287<j) (o a b v : Bool) : trial y j o a b v j=v := by
  rw [trial,send,if_neg (by omega),if_neg (by omega),put,if_pos rfl]

theorem fixed (h : ready y) (r : 58287<j) (o a b v : Bool) (i : Int)
    (g : i≠j) (l : i≠upper o) (u : i≠↑(upper o)-1) :
    trial y j o a b v i=y i := by
  rw [trial,untouched (putReady h r v) _ _ _ _ l u,put,if_neg g]

theorem quietBit (g : quiet y j) (v : Bool) (t : Nat) :
    ray (put y j v) t j=(ray y t j ^^ (y j ^^ v)) := by
  induction t with
  | zero =>
    simp [ray,Rule30.run,put]
  | succ t ih =>
    rw [Carrier.advance,Carrier.advance, (putLow y j v).after t _ (by omega),
      (putLow y j v).after t _ (Int.le_refl _),g,ih,
      localRule,localRule,Bool.false_or,Bool.false_or,Bool.xor_assoc]

theorem ignores (o a b v : Bool) :
    Agree (j-1) (trial y j o a b v) (send o a b y) := by
  intro i l
  rw [trial,send,send,putLow _ _ _ _ l]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin
