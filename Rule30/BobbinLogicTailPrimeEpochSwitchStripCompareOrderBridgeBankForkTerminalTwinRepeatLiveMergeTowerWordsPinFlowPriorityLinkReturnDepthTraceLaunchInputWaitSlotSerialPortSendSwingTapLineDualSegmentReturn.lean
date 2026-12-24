import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualSegmentBoard

/-! One finite preparation runs the chain again after actual depth-six XOR operations. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Segment
open Port.Pipe (Packet)

def index (m n : Nat) := Seek.count (5+32*m) n

def visit (z : Row) (m n : Nat) := Span.receive z 3 (index m n)

variable (u e : Bool) (p : Port.Pipe.Program) (m n : Nat)

theorem time : block 3*(index m n+1)=block (3+(5+32*m))*(n+1) := Seek.time _ _

theorem repeated :
    Match (visit (board u e p m) m n) (board u e p m) (atDepth (31+32*m)) := by
  rw [show 31+32*m=23+(3+(5+32*m)) by omega]
  exact Seek.again (active u e p m) _ _

theorem returned : Holds (visit (board u e p m) m n) 0 30 e p m := by
  have h := repeated u e p m n
  rw [Holds,Use.cell,Bridge.zero,show atDepth 30= -56 by decide]
  refine ⟨(h (-56) (by unfold atDepth;omega)).trans (start u e p m),?_⟩
  intro i l
  apply Eq.trans _ ((prepared u e p m).2 i l)
  rw [Port.Pipe.tape,Port.Pipe.tape,Use.cell,Use.cell,Bridge.zero,Bridge.zero]
  exact h _ (by unfold atDepth;omega)

theorem live :
    let z := board u e p m
    let t := index m n
    let w := written (sample z 2 t) 6
    Dual.Hit z t u (u ^^ e) ∧ w=e ∧ Run (visit z m n) 0 30 w p m := by
  have a := repeated u e p m n
  have q : Span.receive (board u e p m) 3 (index m n) (-56)=e :=
    (a _ (by unfold atDepth;omega)).trans (start u e p m)
  have g := (Dual.live (mode u e p m) (index m n)).2
  have r := g.2.2.2.2.symm.trans q
  rw [q] at g
  exact ⟨g,r,by rw [r];exact physical (returned _ _ _ _ _)⟩

theorem operands (u v : Bool) (p : Port.Pipe.Program) (m : Nat) :
    let z := board u (v ^^ u) p m
    Active z ∧ Stops z ∧ Run z 0 30 (v ^^ u) p m ∧
      ∀n : Nat,Dual.Hit z (index m n) u v ∧ Run (visit z m n) 0 30 (v ^^ u) p m := by
  refine ⟨active _ _ _ _,⟨_,bounded _ _ _ _⟩,execute _ _ _ _,?_⟩
  intro n
  obtain ⟨a,b,c⟩ := live u (v ^^ u) p m n
  rw [show (u ^^ (v ^^ u))=v by cases u <;> cases v <;> rfl] at a
  rw [b] at c
  exact ⟨a,c⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Segment
