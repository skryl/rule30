import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpanSweepLoad

/-! The inlet is held at 000E for a growing number
of whole sweeps after each level arrival. E is physically
present at that arrival, including on the deeper branch. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Span.Sweep
open Use (cell)

variable {z a : Row} {j count : Nat} (h : Seed z) (f : In z j a)
include h f

theorem held (n t : Nat) (l : 2*t<depth z j) :
    cell (receive a j n) t (22+depth z j)=bit (receive a j n) (depth z j) := by
  induction t with
  | zero => rw [cell,Bridge.zero,bit]
  | succ t ih =>
    have p := Use.localStep (receive a j n) t (20+depth z j)
    rw [show 20+depth z j+2=22+depth z j by omega,
      show 20+depth z j+1=22+(depth z j-1) by omega,
      show 20+depth z j=22+(depth z j-2) by omega,
      silent (d:=depth z j-1) h f n t (by omega) (by omega),silent (d:=depth z j-2) h f n t (by omega) (by omega),
      Bool.or_false,Bool.xor_false] at p
    exact p.trans (ih (by omega))

theorem quiet (n i : Nat) (l : 4*count<depth z j) (v : i<count) :
    Port.Pipe.state (receive a j n) (0+2*i) (left z j)=
      Port.Pipe.inlet (bit (receive a j n) (depth z j)) := by
  rw [Port.Pipe.state,Nat.zero_add,position,held h f _ _ (by omega),
    show left z j+2=22+(depth z j-1) by unfold left;omega,
    show left z j+1=22+(depth z j-2) by unfold left;omega,
    show left z j=22+(depth z j-3) by unfold left;omega,
    silent h f n _ (by omega) (by omega),silent h f n _ (by omega) (by omega),
    silent h f n _ (by omega) (by omega)]
  rfl

theorem early (n : Nat) (l : 4*count<depth z j) :
    Port.Pipe.word (receive a j n) (2*count) (left z j)=
      Port.Pipe.rounds (bit (receive a j n) (depth z j)) (word z (receive a j n) j) count := by
  have g := Port.Pipe.execute (fun i v => quiet h f n i l v)
  rw [Nat.zero_add] at g
  exact g

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Span.Sweep
