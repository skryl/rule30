import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingNorAction

/-! Every consecutive pair of recognized stations on any
row with the indicated eastern suffix implements the same
operations. The times refer to ticks of that very row. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor

def initialState (z : Row) (t : Nat) := sample z (t+4) 16

def interim (z : Row) (t : Nat) := sample z (t+2244) 19

def finalState (z : Row) (t : Nat) := sample z (t+6556) 16

def Pass (z : Row) (t s : Nat) :=
  Verified (initialState z t) (interim z t) (finalState z t) (initialState z s)

variable {z : Row} {t s : Nat} (h : Loaded z false)
include h

theorem begins (m : Nat) : initialState z (instant m)=
    flip (change z) (laneBits before (32*phase z+m) 16) := by
  have a := projectWord h m 4 16 (by decide) (by decide)
  rw [show 362+4=366 by decide,opening] at a
  exact a

theorem partialState (m : Nat) : interim z (instant m)=
    flip (change z) (laneBits middle (32*phase z+m) 19) := by
  have a := projectWord h m 2244 19 (by decide) (by decide)
  rw [show 362+2244=2606 by decide,firstWrite] at a
  exact a

theorem endsAt (m : Nat) : finalState z (instant m)=
    flip (change z) (laneBits after (32*phase z+m) 16) := by
  have a := projectWord h m 6556 16 (by decide) (by decide)
  rw [show 362+6556=6918 by decide,secondWrite] at a
  exact a

theorem transition (a : NextHit z t s) : Pass z t s := by
  obtain ⟨n,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := identify h a
  · rw [Pass,on,off,begins h,partialState h,endsAt h,begins h,←Nat.add_assoc,
      ←Nat.mul_add]
    exact (both (phase z+n) _).1
  rw [Pass,off,on,begins h,partialState h,endsAt h,begins h,←Nat.add_assoc,
    ←Nat.mul_add,←Nat.mul_add,←Nat.add_assoc]
  exact (both (phase z+n) _).2

theorem gap (a : NextHit z t s) : t+6556<s := by
  obtain ⟨n,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := identify h a <;> unfold on off instant <;> omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor
