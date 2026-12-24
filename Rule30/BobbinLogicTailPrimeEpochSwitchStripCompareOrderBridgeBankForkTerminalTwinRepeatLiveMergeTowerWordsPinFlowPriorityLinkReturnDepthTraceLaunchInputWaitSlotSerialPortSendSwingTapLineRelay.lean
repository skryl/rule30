import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineTime

/-! When the first test succeeds, the earlier XOR answer
drives both the next XOR and the next command. All masks
are functions of the level and the initial controller. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line

def code (z : Row) (i : Nat) := !firstMask z i

def commandMask (z : Row) (i : Nat) :=
  let a := model z i (code z i)
  let d := depth z i
  written a d ^^ command (advance a i) (d+1)

variable {z a : Row} {i : Nat} (r : Ready z i a)

theorem selected :
    command a (depth z i)≠firstMask z i ↔ command a (depth z i)=code z i :=
  (show ∀c m : Bool,c≠m ↔ c=(!m) by decide) _ _

include r

theorem dispatch (e : command a (depth z i)=code z i) :
    command (advance a i) (depth z i+1)=(written a (depth z i) ^^ commandMask z i) := by
  obtain ⟨u,v⟩ := witness z i (code z i)
  have g := tracking (extended r u (e.trans v.symm))
    (block i+(lag (depth z i+1)+1)) (lag (depth z i)+1)
  rw [←Bridge.add,←Bridge.add (t:=block i) (x:=model z i (code z i))] at g
  exact g

variable (h : Seed z)
include h

theorem relay (e : command a (depth z i)=code z i) :
    let d := depth z i
    let b := advance a i
    Has b (d+1) ∧
    payload b (d+1)=(written a d ^^ secondMask z i (code z i)) ∧
    written b (d+1)=(target b (d+1) ^^ (written a d ^^ secondMask z i (code z i))) ∧
    command b (d+1)=(written a d ^^ commandMask z i) := by
  have f := (firstTest h r).mpr (selected.mpr e)
  have g : payload (advance a i) (depth z i+1)=
      (written a (depth z i) ^^ secondMask z i (code z i)) := by
    have q := transfer r
    rw [e] at q
    rw [payload,show 22+(depth z i+1)+1=22+depth z i+2 by omega]
    exact q
  exact ⟨f,g,by rw [Tap.xor f (enabled h r),g],dispatch r e⟩

theorem enter (e : command a (depth z i)=code z i)
    (l : depth z (i+1)=depth z i+1) :
    Ready z (i+1) (advance a i) := by
  have g := (relay r h e).1
  have q := (bound h.active h.blank (i+1)).2
  rw [l] at q
  intro j u
  rw [l] at u
  by_cases a : j=atDepth (22+(depth z i+1))
  · subst j;exact g.one.trans q.one.symm
  have b := (record h.active h.blank (i+1)).still
  rw [l] at b
  exact (reset h r j (by unfold atDepth at *;omega)).trans
    (b j (by unfold atDepth at *;omega)).symm

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line
