import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWireRelayBoard

/-! A finite layout for every packet count. All five controls
and all packet values share the same depth and clock. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire.Relay

def load (h : Nat) (e x y c a : Bool) (p : Port.Pipe.Program) (m : Nat) :=
  board h e x y c a (Port.Pipe.finite p m)

theorem aligned (m r : Nat) : Aligned (count (4*m) r) m := by
  have v : 0<2^(4*m)*(r+1) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  refine ⟨r+1,?_⟩
  rw [time,count,Nat.sub_add_cancel v,rate,show 8+4*m+1=9+4*m by omega,
    Nat.pow_add,show 2^9=512 by decide,Nat.mul_assoc]

theorem unbounded (m r : Nat) : r<deep (count (4*m) r) := by
  have q : r+1≤2^(4*m)*(r+1) := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  unfold deep count distance rank;omega

variable (h : Nat) (e x y c a : Bool) (p : Port.Pipe.Program) (m : Nat)

theorem active : Active (load h e x y c a p m) := Wire.active _ _ _ _ _

theorem input : Span.In Gap.source 3 (load h e x y c a p m) := Wire.input _ _ _ _ _

theorem stops : Stops (load h e x y c a p m) := by
  have q : ∀i : Nat,8+4*m≤i → tail c a (Port.Pipe.finite p m) i=false := by
    intro i l
    rw [tail,if_neg (by omega),Port.Pipe.finite,if_neg (by omega)]
  exact ⟨_,Wire.finite q _ _ _ _⟩

theorem pinOnly (i : Int) (l : i≠ -56) :
    load h (!e) x y c a p m i=load h e x y c a p m i :=
  Wire.onePin _ _ _ _ _ _ l

theorem stores : Port.Pipe.Stores (load h e x y c a p m) 0 (place h) p m := by
  intro i l
  rw [load,stream,Port.Pipe.finiteCorrect p m i l]

theorem literal :
    Wire.Given (load h e x y c a p m) (rank h) e x y false c :=
  Wire.pending (rank h) e x y (tail c a (Port.Pipe.finite p m))

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire.Relay
