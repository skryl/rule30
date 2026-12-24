import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWireRelayStream

/-! One marker, five independent bits and six fixed bits
form the receiver. The packet code starts immediately behind
the writable relay target, with no correction for control values. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire.Relay

def bits (c a : Bool) : Port.Pipe.Stream
  | 0 => false
  | 1 => c
  | 2 => true
  | 6 => true
  | 7 => a
  | _ => false

def tail (c a : Bool) (v : Port.Pipe.Stream) : Port.Pipe.Stream := fun i =>
  if i<8 then bits c a i else v (i-8)

def board (h : Nat) (e x y c a : Bool) (v : Port.Pipe.Stream) :=
  Wire.board (rank h) e x y (tail c a v)

theorem stampBody : ∀x y c a : Bool,∀i : Fin 8,
    (stamp x y c a).testBit i.val=bits c a (7-i.val) := by decide +kernel

theorem stampFront : ∀x y c a : Bool,
    (stamp x y c a).testBit 8=y ∧ (stamp x y c a).testBit 9=x ∧
      (stamp x y c a).testBit 10=true := by decide

variable (h : Nat) (e x y c a : Bool) (v : Port.Pipe.Stream)

theorem frame :
    Return.Frame (shadow (low (board h e x y c a v)) (deep h)) (atDepth (place h))
      (stamp x y c a) := by
  intro i
  by_cases u : 11≤i
  · have l : stamp x y c a<2^11 := stampWidth x y c a
    rw [shadow,if_neg (by unfold place start atDepth;omega),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide) u))]
  rw [shadow,if_pos (by unfold place start atDepth;omega),
    low,Use.Range.setBit,if_neg (by unfold place start deep distance atDepth;omega)]
  by_cases w : i<8
  · rw [show atDepth (place h)+i=atDepth (start (deep h)+(7-i+1)) by
      unfold place atDepth;omega,stampBody x y c a ⟨i,w⟩]
    have p := Wire.dataBit (rank h) e x y (tail c a v) (7-i)
    rw [tail,if_pos (by omega)] at p
    exact p
  obtain ⟨p,q⟩ := Wire.inputs (rank h) e x y (tail c a v)
  obtain ⟨r,s,t⟩ := stampFront x y c a
  have b : i=8 ∨ i=9 ∨ i=10 := by omega
  rcases b with rfl|rfl|rfl
  · rw [r,show atDepth (place h)+↑(8:Nat)=atDepth (22+deep h+2) by
      unfold place start atDepth;omega]
    exact q
  · rw [s,show atDepth (place h)+↑(9:Nat)=atDepth (22+deep h+1) by
      unfold place start atDepth;omega]
    exact p
  rw [t,show atDepth (place h)+↑(10:Nat)=atDepth (22+deep h) by
    unfold place start atDepth;omega]
  have b := (Wire.placed (rank h) e x y (tail c a v)).far.one
  rw [low,Use.Range.setBit,if_neg (by unfold distance atDepth;omega)] at b
  exact b

theorem ready : Ready (board h e x y c a v) h e x y c a :=
  ⟨Wire.placed _ _ _ _ _,frame _ _ _ _ _ _ _⟩

theorem stream : Port.Pipe.tape (board h e x y c a v) 0 (place h)=v := by
  funext i
  have p := Wire.dataBit (rank h) e x y (tail c a v) (8+i)
  rw [tail,if_neg (by omega),show 8+i-8=i by omega] at p
  rw [Port.Pipe.tape,Use.cell,Bridge.zero,place,
    show start (deep h)+8+i+1=start (deep h)+(8+i+1) by omega]
  exact p

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire.Relay
