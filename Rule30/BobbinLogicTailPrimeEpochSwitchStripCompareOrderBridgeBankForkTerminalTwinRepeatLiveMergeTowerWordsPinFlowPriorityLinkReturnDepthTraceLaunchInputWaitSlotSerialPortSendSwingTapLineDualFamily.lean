import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualAction

/-! A chosen finite word at the later reading time requires
just four further literal cells per packet. Every assignment
occurs exactly once, with both original XOR inputs held fixed. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual
open Use.Range (RangeOf Shows)

def Family (u v : Bool) (m : Nat) (z : Row) :=
  RangeOf (board u v (fun _ => false)) z 30 (4*m)

def Given (z : Row) (n : Nat) (p : Port.Pipe.Program) (m : Nat) :=
  ∀i : Nat,i<m → word (sample z 2 n) i=p i

def time (n : Nat) := block 2*(2*n+1)

theorem visible (z : Row) (n : Nat) (p : Port.Pipe.Program) (m : Nat) :
    Given z n p m ↔ Shows z 30 (4*m) (fun _ => time n) (Port.Pipe.compile p) := by
  have q :
      Port.Pipe.Same (Port.Pipe.tape (sample z 2 n) 0 30) (Port.Pipe.compile p) (4*m) ↔
      Shows z 30 (4*m) (fun _ => time n) (Port.Pipe.compile p) := by
    rw [epochAt,Depth.epoch]
    simp only [Port.Pipe.Same,Port.Pipe.tape,Use.cell,Bridge.zero,Shows,time]
  rw [←q,Port.Pipe.length]
  simp only [Port.Pipe.compiled]
  rfl

theorem layout {z : Row} {u v : Bool} {m : Nat} (f : Family u v m z) :
    High z u v ∧ Stops z := by
  let a := board u v (fun _ => false)
  have g : High a u v := high _ _ _
  refine ⟨⟨?_,(f _ (Or.inr (by decide))).trans g.arg,
    (f _ (Or.inr (by decide))).trans g.old⟩,30+4*m,?_⟩
  · intro i l
    rw [Gap.levelTwo] at l
    have q := g.ready
    rw [Line.Ready,Gap.levelTwo] at q
    exact (f i (Or.inr (by unfold atDepth at *;omega))).trans (q _ l)
  intro i l
  rw [f _ (Or.inl l)]
  exact finite (w:=fun _ => false) (m:=4*m) (fun _ _ => rfl) u v i l

theorem all (u v : Bool) (n : Nat) (p : Port.Pipe.Program) (m : Nat) :
    ∃z : Row,Family u v m z ∧ Given z n p m ∧
      ∀r : Row,Family u v m r → Given r n p m → r=z := by
  obtain ⟨z,f,q⟩ := Use.Range.all (board u v (fun _ => false)) 30 (4*m)
    (fun _ => time n) (Port.Pipe.compile p)
  exact ⟨z,f,(visible _ _ _ _).mpr q,fun r a b =>
    Use.Range.unique a f ((visible _ _ _ _).mp b) q⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual
