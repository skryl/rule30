import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWireRelayPhysical

/-! Compare two launch rows that differ at depth eight only.
An independent remote comparison controls the effect of this
single change on every subsequent target in a packet chain. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire.Relay

def value (z : Row) (h m n i : Nat) :=
  Port.Pipe.carry (visit z h m n) (moment h) (place h) i

variable {h m i : Nat} (w : Aligned h m) (u : i≤m)
include w u

theorem carried (e x y c a : Bool) (p b : Nat → Bool) (n : Nat) :
    value (load h e x y c a (chain p b) m) h m n i=
      fold (select e x y c a) b i := by
  have q := physical w e x y c a (chain p b) n
  have r := (q.2.2.2.1 i u).1
  rw [q.1.2.2.1,Seek.move] at r
  exact r

theorem compare (e x y c a : Bool) (p b : Nat → Bool) (n : Nat) :
    value (load h (!e) x y c a (chain p b) m) h m n i=
      (value (load h e x y c a (chain p b) m) h m n i ^^ (x && (y == c))) := by
  have q : select (!e) x y c a=(select e x y c a ^^ (x && (y == c))) :=
    (show ∀e x y c a : Bool,select (!e) x y c a=(select e x y c a ^^ (x && (y == c)))
      by decide) _ _ _ _ _
  rw [carried w u,carried w u,q]
  cases x && (y == c)
  · rw [Bool.xor_false,Bool.xor_false]
  rw [Bool.xor_true,Bool.xor_true,Seek.difference]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire.Relay
