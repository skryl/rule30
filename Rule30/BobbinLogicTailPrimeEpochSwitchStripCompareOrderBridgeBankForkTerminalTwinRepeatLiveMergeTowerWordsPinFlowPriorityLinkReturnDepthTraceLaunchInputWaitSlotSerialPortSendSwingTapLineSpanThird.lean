import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpanAction
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGapRanks

/-! A two-site gap puts the earlier XOR answer directly
on the enable ray of the next operation. Here the depth-six
answer drives the depth-eight address test and the gate. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Span
set_option maxRecDepth 4096

theorem two {z : Row} {i k : Nat} (e : depth z (stage i k)=depth z i+2)
    (a : Row) (n : Nat) :
    signal z a i k n=written (emit a i k n) (depth z i) := by
  rw [signal,written,e,show 22+(depth z i+2)=22+depth z i+2 by omega]

theorem six (a : Row) (n : Nat) : signal Gap.source a 2 0 n=written (sample a 2 n) 6 := by
  rw [two (show depth Gap.source (stage 2 0)=depth Gap.source 2+2 from Gap.spaced),
    emit,date,Nat.pow_zero,Nat.one_mul,Nat.add_sub_cancel,Gap.levelTwo]

theorem sign : polarity Gap.source 2 0=false := by
  have g := Line.write Gap.prepared (here Gap.prepared 2 0)
  rw [Gap.levelTwo,level] at g
  have p : payload (advance Gap.source 2) 6=false :=
    (Gap.bit 512 1 (by decide)).trans (by decide +kernel)
  have q : target (advance Gap.source 2) 6=true :=
    (Gap.bit 512 0 (by decide)).trans (by decide +kernel)
  rw [polarity,six,level,g,p,q];rfl

variable {a : Row} (f : In Gap.source 3 a)
include f

theorem output (n : Nat) :
    let b := sample a 2 n
    let y := receive a 3 n
    Has b 6 ∧ written b 6=(target b 6 ^^ payload b 6) ∧
    bit y 8=written b 6 ∧ written (sample a 2 (n+1)) 6=(!written b 6) := by
  have r := ready (i:=2) (k:=0) Gap.prepared f n
  rw [emit,date,Nat.pow_zero,Nat.one_mul,Nat.add_sub_cancel] at r
  have g := atLevel Gap.prepared r
  have w := Line.write Gap.prepared r
  rw [Gap.levelTwo] at g w
  have p := transmit (i:=2) (k:=0) Gap.prepared f n
  rw [six,sign,Bool.xor_false,show stage 2 0=3 by rfl,Gap.levelThree] at p
  have v := alternate (i:=2) (k:=0) Gap.prepared f n
  rw [six,six] at v
  exact ⟨g,w,p,v⟩

theorem direct (n : Nat) :
    let b := sample a 2 n
    let y := receive a 3 n
    let e := written b 6
    Use.Carry.Has y 2 29 e (payload y 8) (target y 8)
      (old y 8 ^^ Use.Carry.gate e (payload y 8) (target y 8)) := by
  have q := execute (i:=2) (k:=0) (count:=1) Gap.prepared f n
    (by rw [show stage 2 0=3 by rfl,Gap.levelThree];decide)
  rw [Running,six,sign,Bool.xor_false,show stage 2 0=3 by rfl,Gap.levelThree] at q
  exact (q 0 (by decide)).2.2

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Span
