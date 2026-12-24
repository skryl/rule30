import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualFeedPrefix

/-! On positive returns the earlier depth-six XOR supplies
the first control. A single finite preparation executes
arbitrarily long runs at arbitrarily late launches. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Feed

def count (m n : Nat) := Seek.count (17+4*m) n

def visit (z : Row) (m n : Nat) := Span.receive z 3 (count m n)

variable (u e x y : Bool) (m n : Nat)

theorem matchAt :
    Match (visit (board u e x y) m n) (board u e x y) (atDepth (43+4*m)) := by
  rw [show 43+4*m=23+(3+(17+4*m)) by omega]
  exact Seek.again (active u e x y) _ _

theorem time :
    block 3*(count m n+1)=block (3+(17+4*m))*(n+1) := Seek.time _ _

theorem live :
    let z := board u e x y
    let t := count m n
    let w := written (sample z 2 t) 6
    Dual.Hit z t u (u ^^ e) ∧ w=e ∧ Run (visit z m n) w x y m := by
  have a := matchAt u e x y m n
  have q : Span.receive (board u e x y) 3 (count m n) (-56)=e :=
    (a _ (by unfold atDepth;omega)).trans (start _ _ _ _)
  have g := (Dual.live (mode u e x y) (count m n)).2
  have r := g.2.2.2.2.symm.trans q
  rw [q] at g
  exact ⟨g,r,by rw [r];exact run a⟩

theorem outputs (i : Nat) (l : 2*i≤m) :
    let z := board u e x y
    let t := count m n
    answer (visit z m n) (2*i)=bit (written (sample z 2 t) 6) x y :=
  ((live u e x y m n).2.2.1 _ l).trans (even _ _ _ _)

theorem operands (u v x y : Bool) :
    let z := board u (v ^^ u) x y
    Active z ∧ Stops z ∧ ∀m n : Nat,
      let t := count m n
      Dual.Hit z t u v ∧ Run (visit z m n) (v ^^ u) x y m := by
  refine ⟨active _ _ _ _,⟨_,bounded _ _ _ _⟩,?_⟩
  intro m n
  obtain ⟨q,a,b⟩ := live u (v ^^ u) x y m n
  rw [show (u ^^ (v ^^ u))=v by cases u <;> cases v <;> rfl] at q
  rw [a] at b
  exact ⟨q,b⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Feed
