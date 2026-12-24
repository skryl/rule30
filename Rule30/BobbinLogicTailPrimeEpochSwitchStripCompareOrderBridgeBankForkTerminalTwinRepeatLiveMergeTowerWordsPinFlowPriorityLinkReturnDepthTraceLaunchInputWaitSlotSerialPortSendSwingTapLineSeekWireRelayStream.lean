import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWireRelayEdge

/-! Under one spacing condition for all five launch bits,
the entire finite packet prefix is present unchanged at the
computed leading edge. The remaining suffix is arbitrary. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire.Relay
open Use (cell)

def Aligned (h m : Nat) := rate (8+4*m) ∣ moment h

def Stage (z : Row) (h : Nat) (r : Bool) (p : Port.Pipe.Program) (m i : Nat) :=
  Port.Pipe.carry z (moment h) (place h) i=Port.Pipe.run r p i ∧
  Port.Pipe.Same (Port.Pipe.memory z (moment h) (place h) i)
    (Port.Pipe.finite (fun j => p (i+j)) (m-i)) (4*(m-i))

variable {z : Row} {h m : Nat} {e x y c a : Bool} {p : Port.Pipe.Program}
variable (g : Ready z h e x y c a) (w : Aligned h m)
include g w

theorem intact : Port.Pipe.Same (Port.Pipe.tape z (moment h) (place h))
    (Port.Pipe.tape z 0 (place h)) (4*m) := by
  intro i l
  have v : rate (8+4*m) ∣ delay (deep h) := by rw [stage];exact w
  have b : Has (low z) (deep h) := g.pair.far
  rw [Port.Pipe.tape,Port.Pipe.tape,Nat.add_assoc,beyond z h (i+1) (by omega),
    ←stage,restored b v _ (by unfold place;omega) (by unfold place;omega),
    low,Use.Range.setBit,if_neg (by unfold place start deep distance atDepth;omega),cell,Bridge.zero]

variable (s : Port.Pipe.Stores z 0 (place h) p m)
include s

theorem stored : Port.Pipe.Stores z (moment h) (place h) p m :=
  fun i l => ((Port.Pipe.length m).mp (intact g w) i l).trans (s i l)

theorem running (i : Nat) (l : i≤m) : Stage z h (select e x y c a) p m i := by
  have q := Port.Pipe.restAt (stored g w s) l
  rw [Port.Pipe.Ready,remote g] at q
  exact q

theorem next (i : Nat) (l : i<m) :
    let t := moment h
    let d := place h
    Port.Pipe.head (Port.Pipe.memory z t d i) 0=p i ∧
      Port.Pipe.carry z t d (i+1)=Port.Pipe.apply (Port.Pipe.carry z t d i) (p i) ∧
        Stage z h (select e x y c a) p m (i+1) :=
  ⟨Port.Pipe.read (stored g w s) l,(Port.Pipe.writes (stored g w s) l).1,
    running g w s _ (by omega)⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire.Relay
