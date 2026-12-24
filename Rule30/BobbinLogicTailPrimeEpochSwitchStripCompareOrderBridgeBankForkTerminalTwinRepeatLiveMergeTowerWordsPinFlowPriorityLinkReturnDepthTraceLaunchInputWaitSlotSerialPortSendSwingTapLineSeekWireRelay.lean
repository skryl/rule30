import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWirePhysical

/-! Extend the distant gate to the leading edge of the
depth-eight signal. There an independently writable target can
feed the entire still untouched interval west of that edge. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire.Relay
open Use (cell)

def rank (h : Nat) := 64*h+63

def deep (h : Nat) := distance (rank h)

def meet (h : Nat) := 8*rank h

def moment (h : Nat) := clock (rank h)

def place (h : Nat) := start (deep h)+8

def stamp (x y c a : Bool) := 1058+512*x.toNat+256*y.toNat+64*c.toNat+a.toNat

def select (e x y c a : Bool) := a ^^ ((e && x) && (y == c))

structure Ready (z : Row) (h : Nat) (e x y c a : Bool) : Prop where
  pair : Pair z (rank h) e
  frame : Return.Frame (shadow (low z) (deep h)) (atDepth (place h)) (stamp x y c a)

theorem early (h : Nat) : meet h=512*h+504 := by unfold meet rank;omega

theorem waiting (h : Nat) : meet h<lag (deep h) := by unfold meet deep lag distance;omega

theorem time (h : Nat) : moment h=512*(h+1) := by unfold moment rank clock;omega

theorem stage (h : Nat) : delay (deep h)=moment h := readTime (rank h)

theorem rayAt (h i : Nat) : atDepth (22+deep h+i)+2*↑(meet h)= -62-i := by
  unfold atDepth deep distance meet;omega

theorem leading (h : Nat) : atDepth (place h)+2*↑(moment h)= -56 := by
  unfold atDepth place start deep distance moment clock;omega

theorem stampWidth (x y c a : Bool) : stamp x y c a<2048 := by decide +revert

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire.Relay
