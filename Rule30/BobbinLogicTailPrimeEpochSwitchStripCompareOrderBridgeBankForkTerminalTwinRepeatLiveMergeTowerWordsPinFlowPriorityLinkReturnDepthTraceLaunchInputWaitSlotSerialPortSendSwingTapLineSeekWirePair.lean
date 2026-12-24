import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWire

/-! Two possible records. The first at depth eight is
the measured enable. The second always contains a marker
and otherwise arbitrary data, independent of the enable. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire
open Carrier (ray)

def low (z : Row) := Use.Range.setBit z (-56) false

def pad (z : Row) (e : Bool) : Row := fun i => if i≤ -48 then pulse e i else z i

structure Pair (z : Row) (k : Nat) (e : Bool) : Prop where
  base : z (-48)=true
  mode : z (-56)=e
  far : Has (low z) (distance k)

variable {z : Row} {k : Nat} {e : Bool} (g : Pair z k e)
include g

theorem zero (i : Nat) (l : 0<i) (u : i<distance k) (n : i≠8) :
    z (atDepth (22+i))=false := by
  have a := g.far.clear i l u
  rw [low,Use.Range.setBit,if_neg (by unfold atDepth;omega)] at a
  exact a

theorem split : Match z (pad z e) (atDepth (22+distance k)) := by
  intro j l
  rw [pad]
  split
  next b =>
    rw [pulse]
    by_cases c : j= -56
    · rw [if_pos c,c,g.mode]
    by_cases w : j= -48
    · rw [if_neg c,w,g.base];rfl
    rw [if_neg c,decide_eq_false w]
    have q := zero g (-48-j).toNat (by omega) (by unfold atDepth at l;omega) (by omega)
    rwa [show atDepth (22+(-48-j).toNat)=j by unfold atDepth;omega] at q
  rfl

theorem front (j : Int) (l : -62<j) (u : j≤ -48) :
    ray z (8*k) j=phase e (decide (0<k)) j := by
  have h : Carrier.Agree (-48) (pad z e) (pulse e) :=
    fun i a => by rw [pad,if_pos a]
  have a := carried (split g) (8*k) (j-2*↑(8*k : Nat))
    (by unfold atDepth distance;omega)
  have b : ray z (8*k) j=ray (pad z e) (8*k) j := by
    rw [Bridge.site,Bridge.site,show ↑(8*k : Nat)+(j-2*↑(8*k : Nat))=j-↑(8*k : Nat) by omega] at a
    exact a
  exact (b.trans (h.after _ _ u)).trans (control _ _ _ u)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire
