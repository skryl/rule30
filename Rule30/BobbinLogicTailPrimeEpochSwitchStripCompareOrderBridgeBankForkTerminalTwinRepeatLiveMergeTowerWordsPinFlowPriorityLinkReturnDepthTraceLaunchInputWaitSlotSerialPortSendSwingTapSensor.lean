import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapBoard

/-! Two adjacent rays travel west. The expected values
come from the two launch cells alone. The first departure
from that expectation identifies a marker. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap
open Carrier (ray)

structure Has (z : Row) (d : Nat) : Prop where
  pos : 0<d
  one : z (atDepth (22+d))=true
  clear : ∀i : Nat,0<i → i<d → z (atDepth (22+i))=false

def reference (z : Row) : Row := fun j => if j< -48 then false else z j

def expect (z : Row) := z (-48) || z (-47)

def east (z : Row) (t : Nat) := ray z t (-47) ^^ expect z

def west (z : Row) (t : Nat) := ray z t (-48) ^^ z (-48)

def signal (z : Row) (t : Nat) := east z t || west z t

def First (z : Row) (t : Nat) :=
  0<t ∧ signal z t=true ∧ ∀u : Nat,0<u → u<t → signal z u=false

def address (z : Row) (t : Nat) := 2*t-(east z t).toNat

theorem quiet (z : Row) (t : Nat) (j : Int) (l : j< -48) :
    ray (reference z) t j=false := by
  induction t generalizing j with
  | zero => simp [ray,Rule30.run,reference,l]
  | succ t ih =>
    rw [Carrier.advance,ih _ (by omega),ih _ (by omega),ih _ l]
    rfl

theorem anchor (z : Row) (t : Nat) : ray (reference z) t (-48)=z (-48) := by
  induction t with
  | zero => simp [ray,Rule30.run,reference]
  | succ t ih =>
    rw [Carrier.advance,quiet _ _ _ (by decide),quiet _ _ _ (by decide),ih]
    simp [localRule]

theorem expected (z : Row) (t : Nat) (l : 0<t) : ray (reference z) t (-47)=expect z := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [Carrier.advance,quiet _ _ _ (by decide),show (-47:Int)-1= -48 by decide,anchor]
    cases t with
    | zero => simp [localRule,expect,ray,Rule30.run,reference]
    | succ t =>
      rw [ih (by omega),expect]
      cases z (-48) <;> cases z (-47) <;> rfl

variable {z : Row} {d : Nat}

theorem near (g : Has z d) : Match z (reference z) (atDepth (22+d)) := by
  intro i l
  rw [reference]
  split
  · have q := g.clear (-48-i).toNat (by omega) (by unfold atDepth at l;omega)
    rwa [show atDepth (22+(-48-i).toNat)=i by unfold atDepth;omega] at q
  rfl

theorem marker (g : Has z d) (t : Nat) :
    ray z t (atDepth (22+d)+2*↑t)=(!ray (reference z) t (atDepth (22+d)+2*↑t)) := by
  have p := g.pos
  rw [←Use.Range.diagonal,←Use.Range.diagonal,Use.cell,Use.cell,edge (near g),g.one,
    show reference z (atDepth (22+d))=false from if_pos (by unfold atDepth;omega)]
  simp

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap
