import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualToggle

/-! Every lower sample computes an XOR whose two operands
range independently on the four literal preparations. The
physical answer returns at depth eight, even when the marker
at depth seven itself takes precedence in the next search. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual

def Hit (z : Row) (n : Nat) (u v : Bool) :=
  let b := sample z 2 n
  Has b 6 ∧ payload b 6=u ∧ target b 6=v ∧
    written b 6=(v ^^ u) ∧ Span.receive z 3 n (-56)=written b 6

theorem beginAt (z : Row) (n : Nat) : sample z 2 n=advance (Span.window z 3 n) 2 := by
  rw [epochAt,Depth.epoch,advance,Span.window,Depth.epoch,Bridge.add,Nat.mul_succ,←Nat.mul_assoc]
  rfl

theorem arrive (z : Row) (n : Nat) : Span.receive z 3 n=advance (Span.window z 3 n) 3 := by
  rw [Span.receive,Depth.epoch,Nat.mul_succ,←Bridge.add];rfl

variable {z : Row} {u : Bool} (g : Gap.Mode z u)
include g

theorem maintained (n : Nat) :
    Gap.Mode (Span.window z 3 n) u ∧ Span.window z 3 n (-56)=flip (z (-56)) n := by
  induction n with
  | zero => rw [Span.window,Depth.epoch,Nat.mul_zero,Bridge.zero];simp [flip,g]
  | succ n ih =>
    change Gap.Mode (Span.receive z 3 n) u ∧ Span.receive z 3 n (-56)=_
    rw [arrive,(full ih.1).2,ih.2,advanceFlip]
    exact ⟨(full ih.1).1,rfl⟩

theorem live (n : Nat) :
    Gap.Mode (Span.receive z 3 n) u ∧ Hit z n u (u ^^ Span.receive z 3 n (-56)) := by
  have f := (maintained g n).1
  have t := Gap.available Gap.prepared (Gap.upper g) n
  have a := atLevel Gap.prepared t
  have r := Line.write Gap.prepared t
  rw [Gap.levelTwo] at a r
  obtain ⟨p,q⟩ := half f
  rw [←beginAt] at p q
  have v : target (sample z 2 n) 6=(u ^^ Span.receive z 3 n (-56)) := by
    change sample z 2 n (-56)=_
    rw [q,arrive,(full f).2]
    cases u <;> cases Span.window z 3 n (-56) <;> rfl
  have j : payload (sample z 2 n) 6=u := p
  rw [v,j] at r
  refine ⟨(maintained g (n+1)).1,a,j,v,r,?_⟩
  rw [r]
  cases u <;> cases Span.receive z 3 n (-56) <;> rfl

theorem controls (n : Nat) :
    Span.receive z 3 n (-56)=written (sample z 2 n) 6 :=
  (live g n).2.2.2.2.2

theorem toggles (n : Nat) :
    written (sample z 2 (n+1)) 6=(!written (sample z 2 n) 6) := by
  rw [←controls g,←controls g,arrive z (n+1),(full (maintained g (n+1)).1).2]
  rfl

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual
