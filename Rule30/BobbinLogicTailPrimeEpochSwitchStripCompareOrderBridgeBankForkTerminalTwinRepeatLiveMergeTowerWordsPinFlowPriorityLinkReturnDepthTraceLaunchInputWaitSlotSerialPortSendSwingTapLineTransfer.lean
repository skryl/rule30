import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLine

/-! Two computed bits become successive address tests.
The first polarity is fixed. The second may depend on the
first bit but cannot depend on the XOR target or deeper cells. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line

def model (z : Row) (i : Nat) (c : Bool) :=
  let q := advance z i
  let d := depth z i
  Use.Range.setBit q (atDepth (22+d+1)) (c ^^ command q d ^^ payload q d)

def firstMask (z : Row) (i : Nat) :=
  command (advance z i) (depth z i) ^^ payload (advance z (i+1)) (depth z i)

def secondMask (z : Row) (i : Nat) (c : Bool) :=
  let a := model z i c
  let d := depth z i
  written a d ^^ target (advance a i) d

variable {z a b : Row} {i : Nat} {j : Int}

theorem tracking (g : Match a b j) (t s : Nat) :
    Bridge.east a t j=(Bridge.east a s j ^^ (Bridge.east b s j ^^ Bridge.east b t j)) := by
  rw [edge g t,edge g s]
  exact (show ∀x y e : Bool,(x ^^ e)=((y ^^ e) ^^ (y ^^ x)) by decide) _ _ _

theorem witness (z : Row) (i : Nat) (c : Bool) :
    Ready z i (model z i c) ∧ command (model z i c) (depth z i)=c := by
  dsimp only [model]
  have r := Use.Range.single (advance z i) (atDepth (22+depth z i+1))
    (c ^^ command (advance z i) (depth z i) ^^ payload (advance z i) (depth z i))
  refine ⟨r,?_⟩
  rw [command,Use.cell,edge r,Use.Range.setBit,if_pos rfl]
  change (command (advance z i) (depth z i) ^^
    ((c ^^ command (advance z i) (depth z i) ^^ payload (advance z i) (depth z i)) ^^
      payload (advance z i) (depth z i)))=c
  exact (show ∀x y c : Bool,(x ^^ ((c ^^ x ^^ y) ^^ y))=c by decide) _ _ _

theorem extended (g : Ready z i a) (r : Ready z i b)
    (e : command a (depth z i)=command b (depth z i)) :
    Match a b (atDepth (22+depth z i+2)) := by
  intro j l
  by_cases f : j=atDepth (22+depth z i+1)
  · subst j
    exact Use.Range.recover (both g r) (t:=lag (depth z i)+1) e
  exact both g r _ (by unfold atDepth at *;omega)

theorem compare (g : Ready z i a) :
    payload (advance a i) (depth z i)=(command a (depth z i) ^^ firstMask z i) := by
  have e := tracking (show Match a (advance z i) (atDepth (22+depth z i+1)) from g)
    (block i) (lag (depth z i)+1)
  rw [firstMask,←add]
  exact e

theorem transfer (g : Ready z i a) :
    target (advance a i) (depth z i)=
      (written a (depth z i) ^^ secondMask z i (command a (depth z i))) := by
  obtain ⟨r,e⟩ := witness z i (command a (depth z i))
  exact tracking (extended g r e.symm) (block i) (lag (depth z i)+1)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line
