import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualSegmentReturn

/-! A changed answer reaches a later write exactly when all intervening records pass that difference. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Segment
open Port.Pipe (Packet)

theorem distinguishes (e f : Bool) (r : Packet) :
    update e r≠update f r ↔ e≠f ∧ accepts r=true := by
  unfold update
  generalize accepts r=a
  generalize r.z=b
  cases e <;> cases f <;> cases a <;> cases b <;> decide

theorem append {p : Port.Pipe.Program} (s n : Nat) :
    (∀i : Nat,i<n+1 → accepts (p (s+i))=true) ↔
    (∀i : Nat,i<n → accepts (p (s+i))=true) ∧ accepts (p (s+n))=true := by
  refine ⟨fun g => ⟨fun i l => g i (by omega),g n (by omega)⟩,?_⟩
  rintro ⟨g,h⟩ i l
  by_cases a : i=n
  · rw [a];exact h
  exact g i (by omega)

theorem trace {p q : Port.Pipe.Program} {s : Nat} (g : ∀i : Nat,s≤i → p i=q i)
    (e f : Bool) (n : Nat) :
    result e p (s+n)≠result f q (s+n) ↔ result e p s≠result f q s ∧
      ∀i : Nat,i<n → accepts (p (s+i))=true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [←Nat.add_assoc,result,result,←g _ (by omega),distinguishes,ih,append,and_assoc]

theorem compare {z w : Row} {t d m : Nat} {e f : Bool} {p q : Port.Pipe.Program}
    (a : Run z t d e p m) (b : Run w t d f q m) (g : ∀i : Nat,0<i → p i=q i)
    (n : Nat) (l : 1+n≤m) :
    carry z t d (1+n)≠carry w t d (1+n) ↔
      update e (p 0)≠update f (q 0) ∧ ∀i : Nat,i<n → accepts (p (1+i))=true := by
  rw [(a.1 _ l).1,(b.1 _ l).1,trace (s:=1) g]
  rfl

theorem oneChange (u e : Bool) (p : Port.Pipe.Program) (m n i : Nat) (l : i≤m) :
    let z := visit (board u e p m) m n
    let w := visit (board u (!e) p m) m n
    carry z 0 30 i≠carry w 0 30 i ↔ ∀j : Nat,j<i → accepts (p j)=true := by
  have a := physical (returned u e p m n)
  have b := physical (returned u (!e) p m n)
  have k := trace (p:=p) (q:=p) (s:=0) (fun _ _ => rfl) e (!e) i
  dsimp only
  rw [(a.1 i l).1,(b.1 i l).1]
  simpa [result] using k

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Segment
