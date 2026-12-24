import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGapTransmit

/-! With the pin low, the next independent bit chooses a
phase at depth eight. With the pin high, repeated reads
at seven use alternating operands. Deeper cells are free. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Gap

theorem eight {a : Row} (r : Mode a false) (n : Nat) :
    (Has (next a 2 (2*n)) 8 ↔ a (-56)=false) ∧
    (Has (next a 2 (2*n+1)) 8 ↔ a (-56)=true) := by
  have q := phase prepared (upper r) spaced (literal r) n
  rw [levelTwo] at q
  exact q

theorem seven {a : Row} (r : Mode a true) (n : Nat) :
    let x := next a 2 (2*n)
    let y := next a 2 (2*n+1)
    Has x 7 ∧ Has y 7 ∧ payload x 7=(!payload y 7) ∧ command x 7=(!command y 7) ∧
      written x 7=(target x 7 ^^ payload x 7) ∧ written y 7=(target y 7 ^^ payload y 7) := by
  have q := alternate prepared (upper r) spaced (literal r) n
  rw [levelTwo] at q
  exact q

theorem transmitted {a b : Row} (u : Mode a false) (v : Mode b true) (n : Nat) :
    written (sample b 1 (2*n)) 5=(!written (sample a 1 (2*n)) 5) ∧
    command (sample b 2 n) 6=(!command (sample a 2 n) 6) ∧
    ¬Has (next a 2 n) 7 ∧ Has (next b 2 n) 7 := by
  obtain ⟨_,_,x,g⟩ := linkMode u n
  obtain ⟨_,_,y,f⟩ := linkMode v n
  refine ⟨?_,?_,fun l => Bool.noConfusion (g.mp l),f.mpr rfl⟩
  · rw [(live u n).2.2,(live v n).2.2]
    simp
  rw [x,y,(live u n).2.2,(live v n).2.2]
  cases laterMask source 1 <;> cases commandMask source 1 <;> rfl

theorem grow (i k : Nat) : block (i+k)=block i*2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show i+(k+1)=i+k+1 by omega,recurrence,ih,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]

def visitAt (k n : Nat) := 2^k*(2*n+1)-1

theorem date (a : Row) (k n : Nat) : next a 2 (visitAt k n)=sample a (3+k) n := by
  have p : 0<2^k*(2*n+1) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  rw [next,advance,epochAt,Depth.epoch,Bridge.add,epochAt,Depth.epoch,←Nat.mul_succ,
    show Nat.succ (2*visitAt k n+1)=2*(2^k*(2*n+1)) by unfold visitAt;omega,
    grow 3 k,show block 3=2*block 2 by exact doubled 2]
  congr 1;ac_rfl

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Gap
