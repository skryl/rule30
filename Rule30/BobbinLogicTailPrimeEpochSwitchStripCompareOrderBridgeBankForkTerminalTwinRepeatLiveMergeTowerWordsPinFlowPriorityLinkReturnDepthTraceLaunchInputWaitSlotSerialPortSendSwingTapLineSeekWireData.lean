import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWirePair

/-! At time 8k the distant five cells are still exactly
their launch values, even with the depth-eight marker present.
The remaining interaction takes just eight ticks. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire
open Carrier (ray)
open Use (cell)

theorem readTime (k : Nat) : delay (distance k)=clock k := by
  unfold distance delay lag clock;omega

variable {z : Row} {k : Nat} {e : Bool} (g : Pair z k e)
include g

theorem distant (i : Nat) (l : 0<i) (u : i≤4) :
    cell (low z) (8*k) (22+distance k+i)=low z (atDepth (22+distance k+i)) := by
  have a := g.far
  have f := scale (growth a 2) k
  rw [show rate 2=8 by decide] at f
  rw [through a _ (by unfold lag distance;omega) _ (by omega),cell,
    f _ (by unfold start atDepth;omega),shadow,if_pos (by unfold atDepth;omega)]

theorem literal (i : Nat) (u : i≤4) :
    ray z (8*k) (-62-i)=z (atDepth (22+distance k+i)) := by
  have same : Carrier.Agree (-57) z (low z) :=
    fun j l => by rw [low,Use.Range.setBit,if_neg (by omega)]
  rw [same.after _ _ (by omega),
    show (-62:Int)-i=atDepth (22+distance k+i)+2*↑(8*k : Nat) by unfold atDepth distance;omega,
    ←Use.Range.diagonal]
  have p : cell (low z) (8*k) (22+distance k+i)=low z (atDepth (22+distance k+i)) := by
    by_cases a : i=0
    · rw [a,Nat.add_zero,maintained g.far (by unfold lag distance;omega),g.far.one]
    exact distant g i (by omega) u
  rw [p,low,Use.Range.setBit,if_neg (by unfold atDepth distance;omega)]

theorem marker :
    ray z (8*k) (-62)=true := by
  have b := literal g 0 (by decide)
  rw [Int.ofNat_zero,Int.sub_zero,Nat.add_zero] at b
  have p := g.far.one
  rw [low,Use.Range.setBit,if_neg (by unfold atDepth distance;omega)] at p
  exact b.trans p

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire
