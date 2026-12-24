import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendOperate

/-! A literal initial patch. Set a single control bit and
place an arbitrary word at the common destination. No bit
of the word or the intervening strip depends on the control. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send

def board (i p : Nat) (v : Bool) (w : Nat → Bool) : Row := fun j =>
  if j=atDepth (port i) then v else
  if j≤atDepth (target i p) then w (atDepth (target i p)-j).toNat else seed j

variable {i p : Nat} {v : Bool} {w : Nat → Bool}

theorem control (i p : Nat) (v : Bool) (w : Nat → Bool) :
    board i p v w (atDepth (port i))=v := by rw [board,if_pos rfl]

theorem only (i p : Nat) (w : Nat → Bool) (j : Int) (l : j≠atDepth (port i)) :
    board i p false w j=board i p true w j := by simp [board,l]

theorem loaded (i p : Nat) (v : Bool) (w : Nat → Bool) : Controller (board i p v w) := by
  intro j
  rw [board,if_neg (by unfold atDepth port;omega),if_neg (by unfold atDepth target port;omega)]
  exact Launch.original j

theorem prefixClear (i p : Nat) (v : Bool) (w : Nat → Bool) :
    Clear (board i p v w) (rankDepth i) := by
  intro j l u
  rw [board,if_neg (by unfold atDepth port;omega),if_neg (by unfold atDepth target port;omega),
    seed,west _ _ _ (by unfold atDepth;omega)]

theorem gap (i p : Nat) (v : Bool) (w : Nat → Bool) :
    Empty (board i p v w) (port i) (target i p) := by
  intro j l u
  rw [board,if_neg (by unfold atDepth;omega),if_neg (by unfold atDepth;omega),
    seed,west _ _ _ (by unfold atDepth;omega)]

variable (l : 0<p)
include l

theorem literal (i : Nat) (v : Bool) (w : Nat → Bool) (j : Nat) :
    operand (board i p v w) i p j=w j := by
  rw [operand,board,if_neg (by unfold atDepth target;omega),if_pos (by unfold atDepth;omega)]
  congr 1
  unfold atDepth;omega

theorem targetBit (i : Nat) (v : Bool) (w : Nat → Bool) :
    old (board i p v w) i p=w 0 := literal l i v w 0

omit l in
theorem finite {n : Nat} (a : ∀j : Nat,n<j → w j=false) :
    Ends (board i p v w) := by
  apply Port.finite (loaded i p v w) (d:=target i p+n)
  intro j u
  rw [board,if_neg (by unfold atDepth target at *;omega),if_pos (by unfold atDepth at *;omega)]
  exact a _ (by unfold atDepth at *;omega)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send
