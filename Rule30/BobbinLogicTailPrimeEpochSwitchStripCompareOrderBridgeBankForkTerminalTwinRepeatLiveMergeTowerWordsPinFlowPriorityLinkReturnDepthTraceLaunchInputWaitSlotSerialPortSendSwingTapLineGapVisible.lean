import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGapArbitrary

/-! The earlier XOR and the second command have precisely
the same raw polarity, even with arbitrary deeper bits.
They occupy the same eastbound ray at two different times. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Gap
open Use (cell)

theorem rawBit (r t j : Nat) (l : r<1024) :
    Bridge.east (Bridge.east source (16384*r)) t (-56+↑j)=
      (roll matrix t).testBit (1024*j+r) := by
  obtain ⟨_,b,f⟩ := history r l
  exact ((flow b t) j).trans (project f t j).symm

set_option exponentiation.threshold 80000
set_option maxHeartbeats 5000000

theorem rawLow :
    written (sample source 1 0) 5=false ∧ command (sample source 2 0) 6=false := by
  rw [level,level]
  exact ⟨(rawBit 256 4 1 (by decide)).trans (by decide +kernel),
    (rawBit 512 4 1 (by decide)).trans (by decide +kernel)⟩

theorem signs : laterMask source 1=false ∧ commandMask source 1=false := by
  have p := (live baseMode 0).2.2
  have g := (linkMode baseMode 0).2.2.1
  change written (sample source 1 0) 5=_ at p
  change command (sample source 2 0) 6=(written (sample source 1 0) 5 ^^ _) at g
  rw [rawLow.1,Bool.xor_false] at p
  rw [rawLow.1,rawLow.2,Bool.false_xor] at g
  exact ⟨p.symm,g.symm⟩

theorem line {a : Row} {p : Bool} (u : Mode a p) (n : Nat) :
    written (sample a 1 (2*n)) 5=p ∧ command (sample a 2 n) 6=p := by
  have g := (live u n).2.2
  have f := (linkMode u n).2.2.1
  rw [signs.1,Bool.false_xor] at g
  rw [g,signs.2,Bool.xor_false] at f
  exact ⟨g,f⟩

theorem timing {a : Row} {p : Bool} (u : Mode a p) (n : Nat) :
    cell a (4194304*(4*n+1)+4) 29=p ∧ cell a (4194304*(4*n+2)+4) 29=p ∧
      (Has (Bridge.east a (4194304*(4*n+4))) 7 ↔ p=true) := by
  obtain ⟨g,h⟩ := line u n
  have q := (linkMode u n).2.2.2
  rw [written,advanceAt] at g
  rw [command,advanceAt] at h
  rw [next,advance,epochAt,Depth.epoch,Bridge.add] at q
  rw [show 4194304*(4*n+1)=block 1*(2*(2*n)+1) by rw [show block 1=4194304 by decide];omega,
    show 4194304*(4*n+2)=block 2*(2*n+1) by rw [show block 2=8388608 by decide];omega,
    show 4194304*(4*n+4)=block 2*(2*n+1)+block 2 by rw [show block 2=8388608 by decide];omega]
  exact ⟨g,h,q⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Gap
