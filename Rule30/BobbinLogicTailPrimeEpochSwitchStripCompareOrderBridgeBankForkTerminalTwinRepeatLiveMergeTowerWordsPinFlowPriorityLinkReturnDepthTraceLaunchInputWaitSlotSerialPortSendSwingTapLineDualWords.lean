import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualFamily

/-! At every visit, all joint choices of two earlier XOR
inputs and an arbitrarily wide later packet word can occur.
At the later tick both the XOR and the retained first input
control the full word. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual

def Run (z : Row) (n : Nat) (u v : Bool) (p : Port.Pipe.Program) (m : Nat) :=
  let d := Span.window z 3 n
  let b := sample z 2 n
  let e := written d 6
  Has d 6 ∧ payload d 6=u ∧ target d 6=v ∧ e=(v ^^ u) ∧ b (-56)=e ∧
  Port.Pipe.Stores b 0 30 p m ∧
  Port.Pipe.Stores b 2 30 (Port.Pipe.sweep (inlet u e) p) m ∧
  Port.Pipe.word b 2 27=Port.Pipe.sweep (inlet u e) (word b)

theorem execute {u v : Bool} {z : Row} {m n : Nat} {p : Port.Pipe.Program}
    (g : High z u v) (s : Given z n p m) : Run z n u (flip v n) p m := by
  obtain ⟨l,r,f,q,_⟩ := every g n
  have b := forever g n
  refine ⟨l,b.arg,b.old,r,f,s,?_,q⟩
  change ∀i : Nat,i<m → Port.Pipe.word (sample z 2 n) 2 27 i=_
  rw [q]
  exact (Port.Pipe.firstSame _).mpr s

theorem arbitrary (u v : Bool) (n : Nat) (p : Port.Pipe.Program) (m : Nat) :
    ∃z : Row,Family u (flip v n) m z ∧ Active z ∧ Stops z ∧ Run z n u v p m := by
  obtain ⟨z,f,s,_⟩ := all u (flip v n) n p m
  obtain ⟨h,g⟩ := layout f
  have j := execute h s
  rw [show flip (flip v n) n=v by simp [flip]] at j
  exact ⟨z,f,active h,g,j⟩

theorem firstPacket {u v : Bool} {z : Row} {p : Port.Pipe.Program} {m n : Nat}
    (s : Run z n u v p (m+1)) :
    let b := sample z 2 n
    Port.Pipe.state b 2 31=update u (v ^^ u) (p 0) := by
  obtain ⟨_,_,_,r,_,_,q,_⟩ := s
  have t := q 0 (by omega)
  rw [r] at t
  have a := Port.Pipe.retained (sample z 2 n) 0 27 0
  change Port.Pipe.word (sample z 2 n) 2 27 0=Port.Pipe.state (sample z 2 n) 2 31 at a
  exact a.symm.trans (t.trans (gate _ _ _))

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual
