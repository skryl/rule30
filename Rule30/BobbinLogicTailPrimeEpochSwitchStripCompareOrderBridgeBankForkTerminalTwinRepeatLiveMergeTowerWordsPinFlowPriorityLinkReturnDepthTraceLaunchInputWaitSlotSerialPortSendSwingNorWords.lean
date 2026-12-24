import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingNorKey

/-! Three literal data cells follow the moving operand.
The fourth is free even after choosing a reference phase,
since changing it complements that entire ray. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor
open Use (cell)

structure Bits where
  r : Bool
  w : Bool
  k : Bool
  b : Bool
deriving DecidableEq

def group (f : Nat → Bool) (d : Nat) : Bits := ⟨f d,f 20,f 21,f 22⟩

def sample (z : Row) (t d : Nat) := group (cell z t) d

def laneBits (a m d : Nat) := group (wire a m) d

def flip (v : Bool) (a : Bits) : Bits := {a with b:=a.b ^^ v}

def change (z : Row) :=
  z (atDepth 22) ^^ core (phase z) (atDepth 22)

theorem relative (p m t d : Nat) :
    cell (core p) (instant m+t) d=
      cell (entry source (2*(32*p+m))) (362+t) d := by
  simp only [cell,core,entry,epoch,Bridge.add]
  rw [show 8192*(2*(32*p))+(instant m+t)=8192*(2*(32*p+m))+(362+t) by
    unfold instant;omega]

variable {z : Row} (h : Loaded z false)
include h

theorem slice (m t d : Nat) (l : 16≤d) (u : d<22) :
    cell z (instant m+t) d=wire (strip (362+t)) (32*phase z+m) d := by
  have a : cell z (instant m+t) d=cell (core (phase z)) (instant m+t) d :=
    carried (aligned h) _ _ (by unfold atDepth;omega)
  rw [a,relative,narrow _ _ _ l (by omega)]

theorem last (m t : Nat) :
    cell z (instant m+t) 22=
      (wire (strip (362+t)) (32*phase z+m) 22 ^^ change z) := by
  have a : cell z (instant m+t) 22=(cell (core (phase z)) (instant m+t) 22 ^^ change z) :=
    edge (aligned h) _
  rw [a,relative,narrow _ _ _ (by decide) (by decide)]

theorem projectWord (m t d : Nat) (l : 16≤d) (u : d<22) :
    sample z (instant m+t) d=
      flip (change z) (laneBits (strip (362+t)) (32*phase z+m) d) := by
  rw [sample,group,slice h _ _ _ l u,slice h _ _ 20 (by decide) (by decide),
    slice h _ _ 21 (by decide) (by decide),last h]
  rfl

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor
