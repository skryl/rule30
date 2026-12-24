import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWireRoute

/-! An arbitrarily distant physical Toffoli controlled by
the current depth-six XOR and a second independent operand.
Its result combines with another XOR one tick later. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire

def Runs (z : Row) (k n : Nat) (e x y a b : Bool) :=
  let s := sample z 2 n
  let r := Span.receive z 3 n
  let d := choice k e
  Has s 6 ∧ written s 6=(target s 6 ^^ payload s 6) ∧ written s 6=e ∧
    Has r d ∧ First r (lag d) ∧ address r (lag d)=d ∧ Act r k (written s 6) x y a b

variable {z : Row} {k n : Nat} {e x y a b : Bool}

theorem live (f : Span.In Gap.source 3 z) (g : Given (Span.receive z 3 n) k e x y a b) :
    Runs z k n e x y a b := by
  obtain ⟨p,r,v,_⟩ := Span.output f n
  have q : written (sample z 2 n) 6=e := v.symm.trans g.1.mode
  have w := selects g.1
  exact ⟨p,r,q,w,(hit w).1,(hit w).2,by rw [q];exact act g⟩

theorem periodicGate (k : Nat) (e x y : Bool) (v : Port.Pipe.Stream) (n : Nat) :
    Runs (board k e x y v) k (count (distance k+4) n) e x y (v 0) (v 1) := by
  apply live (input _ _ _ _ _)
  exact keep (pending _ _ _ _ _) (again (active _ _ _ _ _) (distance k+4) n)

theorem finite {v : Port.Pipe.Stream} {m : Nat} (h : ∀i : Nat,m≤i → v i=false)
    (k : Nat) (e x y : Bool) : Port.Stops (board k e x y v) (start (distance k)+m) := by
  intro j l
  rw [board,Port.Pipe.mount,if_pos (by unfold atDepth at *;omega)]
  exact h _ (by unfold atDepth at *;omega)

def bits (a b : Bool) : Port.Pipe.Stream := fun i =>
  if i=0 then a else if i=1 then b else false

theorem literalGate (k : Nat) (e x y a b : Bool) :
    let z := board k e x y (bits a b)
    Active z ∧ Stops z ∧ Act z k e x y a b ∧
    ∀n : Nat,Runs z k (count (distance k+4) n) e x y a b := by
  have v : ∀i : Nat,2≤i → bits a b i=false := by
    intro i l;rw [bits,if_neg (by omega),if_neg (by omega)]
  exact ⟨active _ _ _ _ _,⟨_,finite v _ _ _ _⟩,act (pending k e x y (bits a b)),
    periodicGate k e x y (bits a b)⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire
