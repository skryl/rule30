import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapControl

/-! A level starts with an occupied site. In the case B = 1
the two sites behind it produce a comparison and a written XOR.
They form the first two candidates of the next search. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line
open Use (cell)

structure Seed (z : Row) : Prop where
  active : Active z
  blank : Port.Stops z 22
  one : z (-48)=true

def advance (z : Row) (i : Nat) := Bridge.east z (block i)

def Ready (z : Row) (i : Nat) (a : Row) :=
  Match a (advance z i) (atDepth (22+depth z i+1))

def command (a : Row) (d : Nat) := cell a (lag d+1) (22+d+1)

variable {z a b : Row} {i : Nat}

theorem setup (w k : Bool) : Seed (blank w k true) :=
  ⟨startBlank _ _ _,clear _ _ _,liveBlank _ _⟩

theorem add (z : Row) (i : Nat) :
    advance (advance z i) i=advance z (i+1) := by
  rw [advance,advance,advance,Bridge.add,recurrence]

theorem level (z : Row) (i : Nat) : sample z i 0=advance z i := by
  rw [epochAt,Depth.epoch,Nat.mul_one];rfl

theorem both (g : Ready z i a) (r : Ready z i b) :
    Match a b (atDepth (22+depth z i+1)) :=
  fun j l => (g j l).trans (r j l).symm

theorem assigned (r : Ready z i a) {n : Nat} (u : Use.Range.RangeOf a b (22+depth z i) n) :
    Ready z i b :=
  fun j l => (u j (Or.inr (by unfold atDepth at *;omega))).trans (r j l)

variable (h : Seed z)
include h

theorem here (i n : Nat) : Ready z i (sample z i n) := by
  have r := record h.active h.blank i
  rw [Ready,epochAt,Depth.epoch,Nat.mul_succ,←Bridge.add]
  intro j l
  exact carried (Depth.even r n) (block i) j (by unfold atDepth at *;omega)

theorem atLevel (r : Ready z i a) : Has a (depth z i) := by
  have g := (bound h.active h.blank i).2
  exact ⟨g.pos,(r _ (by unfold atDepth;omega)).trans g.one,
    fun j l u => (r _ (by unfold atDepth;omega)).trans (g.clear j l u)⟩

theorem back (r : Ready z i a) : Match a z (atDepth (22+depth z i)) := by
  intro j l
  exact (r _ (by unfold atDepth at *;omega)).trans
    ((record h.active h.blank i).still j l)

theorem high (r : Ready z i a) : a (-48)=true := by
  have p := (atLevel h r).pos
  exact (back h r _ (by unfold atDepth;omega)).trans h.one

theorem write (r : Ready z i a) :
    written a (depth z i)=(target a (depth z i) ^^ payload a (depth z i)) :=
  Tap.xor (atLevel h r) (high h r)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line
