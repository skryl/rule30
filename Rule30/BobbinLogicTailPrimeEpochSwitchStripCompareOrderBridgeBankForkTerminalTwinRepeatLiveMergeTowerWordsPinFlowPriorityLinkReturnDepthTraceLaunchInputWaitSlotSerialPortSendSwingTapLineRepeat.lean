import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLinePins

/-! Every triple of outcomes recurs on one and the same row.
After eight visits to this level the whole prefix through
the subsequent write target has returned. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line

theorem sixteen (i : Nat) : block (i+4)=block i*16 := by
  rw [recurrence,recurrence,recurrence,recurrence];omega

variable {z a : Row} {i n : Nat} {c w v : Bool} (h : Seed z) (f : Family z i a)
include h f

theorem fix (m : Nat) : Fix a (block (i+m)) (atDepth (22+depth z i+m)) := by
  induction m with
  | zero =>
    have g : Match a z (atDepth (22+depth z i)) :=
      fun j l => f j (Or.inr (by omega))
    intro j l
    exact ((carried g (block i) j l).trans
      ((record h.active h.blank i).still j l)).trans (g j l).symm
  | succ m ih =>
    rw [show i+(m+1)=i+m+1 by omega,recurrence,
      show atDepth (22+depth z i+(m+1))=atDepth (22+depth z i+m)-1 by unfold atDepth;omega]
    exact Depth.twice ih

theorem revisit (n m : Nat) :
    Match (sample a i (n+8*m)) (sample a i n) (atDepth (22+depth z i+4)) := by
  have l : block i*(2*(n+8*m)+1)=block (i+4)*m+block i*(2*n+1) := by
    rw [show 2*(n+8*m)+1=16*m+(2*n+1) by omega,Nat.mul_add,←Nat.mul_assoc,sixteen]
  rw [epochAt,epochAt,Depth.epoch,Depth.epoch,l,←Bridge.add]
  exact carried (scale (fix h f 4) m) _

theorem retains (q : Data (sample a i n) i (depth z i) c w v) (m : Nat) :
    Data (sample a i (n+8*m)) i (depth z i) c w v := by
  have g := revisit h f n m
  constructor
  · rw [command,Use.cell,carried g _ _ (by unfold atDepth;omega)]
    exact q.test
  · rw [written,Use.cell,carried g _ _ (by unfold atDepth;omega)]
    exact q.answer
  rw [target,advance,carried g _ _ (by unfold atDepth;omega)]
  exact q.old

omit f in
theorem recurrent (i n : Nat) (c w v : Bool) :
    ∃a : Row,Family z i a ∧ Stops a ∧
      ∀m : Nat,
        let q := sample a i (n+8*m)
        Ready z i q ∧ Data q i (depth z i) c w v := by
  obtain ⟨a,g,q,_⟩ := inputs z i n c w v
  exact ⟨a,g,finite h g,fun m => ⟨read h g _,retains h g q m⟩⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line
