import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineRelay

/-! For adjacent generated levels an actual earlier write
also selects the next depth on a third launch. In a gap
the intervening marker instead persists on this schedule. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line

def later (a : Row) (i : Nat) := advance (advance a i) (i+1)

def laterMask (z : Row) (i : Nat) := commandMask z i ^^ firstMask z (i+1)

variable {z a : Row} {i : Nat} (h : Seed z) (r : Ready z i a)
  (e : command a (depth z i)=code z i)
include h r e

theorem nested (l : depth z (i+1)=depth z i+1) :
    let d := depth z i
    Has (advance a i) (d+1) ∧
    command (advance a i) (d+1)=(written a d ^^ commandMask z i) ∧
    (Has (later a i) (d+2) ↔ written a d≠laterMask z i) := by
  have g := firstTest h (enter r h e l)
  rw [l,dispatch r e] at g
  refine ⟨(relay r h e).1,dispatch r e,g.trans ?_⟩
  exact (show ∀x y m : Bool,(x ^^ y)≠m ↔ x≠(y ^^ m) by decide) _ _ _

theorem stuck (l : depth z i+1<depth z (i+1)) (n : Nat) :
    Has (Depth.epoch (advance a i) (block (i+1)) n) (depth z i+1) := by
  have g := reset h r
  have q := scale (record h.active h.blank (i+1)).still n
  have c := (relay r h e).1
  rw [Depth.epoch]
  refine ⟨by omega,?_,?_⟩
  · rw [show 22+(depth z i+1)=22+depth z i+1 by omega,edge g,
      q _ (by unfold atDepth;omega)]
    have u := c.one
    rw [show 22+(depth z i+1)=22+depth z i+1 by omega] at u
    rw [u];simp
  intro j v t
  rw [carried g _ _ (by unfold atDepth;omega),q _ (by unfold atDepth;omega),
    h.blank _ (by unfold atDepth;omega)]

theorem progression :
    Has (later a i) (depth z i+2) ↔
      depth z (i+1)=depth z i+1 ∧ written a (depth z i)≠laterMask z i := by
  have g := increase h.active h.blank i
  by_cases l : depth z (i+1)=depth z i+1
  · rw [(nested h r e l).2.2];simp [l]
  have v := stuck h r e (by omega) 1
  rw [Depth.epoch,Nat.mul_one] at v
  refine ⟨fun p => ?_,fun p => False.elim (l p.1)⟩
  have w : depth z i+2=depth z i+1 := distinct p v
  omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line
