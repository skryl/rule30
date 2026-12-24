import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpanGate

/-! Four literal cells cover all sixteen arrival states,
each once on every visit. The chosen state recurs on the
same input after at most sixteen arrival periods. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Span
open Use.Range (RangeOf)

def Family (z : Row) (j : Nat) (a : Row) := RangeOf z a (21+depth z j) 4

def Data (z a : Row) (j n : Nat) (u x y w : Bool) :=
  Use.Carry.Has (receive a j n) 0 (21+depth z j) u x y w

theorem inputs (z : Row) (j n : Nat) (u x y w : Bool) :
    ∃a : Row,Family z j a ∧ Data z a j n u x y w ∧
      ∀b : Row,Family z j b → Data z b j n u x y w → b=a := by
  obtain ⟨a,g,q,v⟩ := Use.Carry.assignments z (block j*(n+1)) 0 0 (21+depth z j) u x y w
  simp only [Depth.epoch,Nat.mul_zero,Nat.zero_add,Nat.mul_one] at q v
  exact ⟨a,g,q,v⟩

variable {z a : Row} {j n : Nat} {u x y w : Bool}

theorem valid (g : Family z j a) : In z j a :=
  fun l v => g _ (Or.inr (by unfold atDepth at *;omega))

theorem mode (q : Data z a j n u x y w) : bit (receive a j n) (depth z j)=u := by
  have e := q.enable
  rw [Use.cell,Bridge.zero,show 21+depth z j+1=22+depth z j by omega] at e
  exact e

variable (h : Seed z)
include h

theorem finite (g : Family z j a) : Stops a := by
  refine ⟨21+depth z j+4,?_⟩
  intro l v
  rw [g _ (Or.inl v),h.blank _ (by unfold atDepth at *;omega)]

theorem fix (f : In z j a) (k : Nat) :
    Fix a (block (j+k)) (atDepth (22+depth z j+k)) := by
  induction k with
  | zero =>
    intro l v
    exact ((carried f (block j) l v).trans
      ((record h.active h.blank j).still l v)).trans (f l v).symm
  | succ k ih =>
    rw [show j+(k+1)=j+k+1 by omega,recurrence,
      show atDepth (22+depth z j+(k+1))=atDepth (22+depth z j+k)-1 by unfold atDepth;omega]
    exact Depth.twice ih

theorem revisit (f : In z j a) (m : Nat) :
    Match (receive a j (n+16*m)) (receive a j n) (atDepth (22+depth z j+4)) := by
  have e : block j*(n+16*m+1)=block (j+4)*m+block j*(n+1) := by
    rw [show n+16*m+1=16*m+(n+1) by omega,Nat.mul_add,←Nat.mul_assoc,Line.sixteen]
  rw [receive,receive,Depth.epoch,Depth.epoch,e,←Bridge.add]
  exact carried (scale (fix h f 4) m) _

theorem returns (f : In z j a) (q : Data z a j n u x y w) (m : Nat) :
    Data z a j (n+16*m) u x y w := by
  have g := revisit (n:=n) h f m
  constructor <;> rw [Use.cell,carried g _ _ (by unfold atDepth;omega)]
  · exact q.enable
  · exact q.drive
  · exact q.compare
  exact q.old

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Span
