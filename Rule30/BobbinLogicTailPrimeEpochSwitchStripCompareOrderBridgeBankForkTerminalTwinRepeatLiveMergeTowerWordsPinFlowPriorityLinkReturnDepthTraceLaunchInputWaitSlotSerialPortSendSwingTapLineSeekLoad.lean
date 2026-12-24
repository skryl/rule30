import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekStream

/-! Place one marker, two literal operands and an arbitrary
finite packet code on the selector seed. No packet or spacing
depends on either operand or on their XOR. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek

def load (z : Row) (d : Nat) (x y : Bool) (p : Port.Pipe.Program) (m : Nat) : Row :=
  Port.Pipe.mount (fun i => if i=atDepth (22+d) then true else
    if i=atDepth (22+d+1) then x else if i=atDepth (22+d+2) then y else z i)
    (start d) (Port.Pipe.finite p m)

variable {z : Row} {d : Nat} (x y : Bool) (p : Port.Pipe.Program) (m : Nat)

theorem before (z : Row) (d : Nat) :
    Match (load z d x y p m) z (atDepth (22+d)) := by
  intro i l
  rw [load,Port.Pipe.mount,if_neg (by unfold start atDepth at *;omega),
     if_neg (by omega),if_neg (by unfold atDepth at *;omega),if_neg (by unfold atDepth at *;omega)]

theorem literal (z : Row) (d : Nat) :
    payload (load z d x y p m) d=x ∧ target (load z d x y p m) d=y := by
  simp only [payload,target,load,Port.Pipe.mount,start]
  constructor
  · rw [if_neg (by unfold atDepth;omega),if_neg (by unfold atDepth;omega),if_pos trivial]
  rw [if_neg (by omega),if_neg (by unfold atDepth;omega),
    if_neg (by unfold atDepth;omega),if_pos trivial]

theorem finite (z : Row) (d : Nat) :
    Port.Stops (load z d x y p m) (start d+4*m) := by
  intro i l
  rw [load,Port.Pipe.mount,if_pos (by unfold atDepth at *;omega),Port.Pipe.finite,
    if_neg (by unfold atDepth at *;omega)]

theorem suffix (z : Row) (d : Nat) :
    Port.Pipe.tape (load z d x y p m) 0 (start d)=Port.Pipe.finite p m :=
  Port.Pipe.mounted _ _ _

variable (h : Seed z)
include h

theorem active (d : Nat) : Active (load z d x y p m) :=
  fun i => (before x y p m z d _ (by unfold atDepth;omega)).trans (h.active i)

theorem selected (l : 0<d) : Has (load z d x y p m) d := by
  refine ⟨l,?_,?_⟩
  · rw [load,Port.Pipe.mount,if_neg (by unfold start atDepth;omega),if_pos rfl]
  intro i v u
  rw [before x y p m z d _ (by unfold atDepth;omega),h.blank _ (by unfold atDepth;omega)]

theorem armed (l : 0<d) (w : rate (4*m) ∣ delay d) : Armed (load z d x y p m) d p m := by
  refine ⟨selected x y p m h l,?_,w,Port.Pipe.holds _ _ _ _⟩
  rw [before _ _ _ _ z d _ (by unfold atDepth;omega),h.one]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek
