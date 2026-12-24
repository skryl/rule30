import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualSegment

/-! One correction table, calculated on the four-bit record alone, isolates the later raw program. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Segment
open Port.Pipe (Packet)

def code : Packet → Nat
  | ⟨false,false,false,false⟩ => 0x6159c600
  | ⟨false,false,false,true ⟩ => 0x61063680
  | ⟨false,false,true, false⟩ => 0x61041240
  | ⟨false,false,true, true ⟩ => 0x610636c0
  | ⟨false,true, false,false⟩ => 0x61055c20
  | ⟨false,true, false,true ⟩ => 0x610636a0
  | ⟨false,true, true, false⟩ => 0x61041260
  | ⟨false,true, true, true ⟩ => 0x6159a8e0
  | ⟨true, false,false,false⟩ => 0x61063710
  | ⟨true, false,false,true ⟩ => 0x61055b90
  | ⟨true, false,true, false⟩ => 0x61041250
  | ⟨true, false,true, true ⟩ => 0x6159a8d0
  | ⟨true, true, false,false⟩ => 0x61055c30
  | ⟨true, true, false,true ⟩ => 0x610636b0
  | ⟨true, true, true, false⟩ => 0x6159c570
  | ⟨true, true, true, true ⟩ => 0x61057ff0

def raw (r : Packet) := (code r).testBit

theorem literal (r : Packet) :
    Port.Pipe.head (raw r) 0=idle ∧ Port.Pipe.head (raw r) 4=r ∧
    (code r >>> 24)=0x61 := by
  rcases r with ⟨l,x,y,a⟩
  exact (show ∀l x y a : Bool,let s : Packet := ⟨l,x,y,a⟩
    Port.Pipe.head (raw s) 0=idle ∧ Port.Pipe.head (raw s) 4=s ∧
    (code s >>> 24)=0x61 by decide +kernel) _ _ _ _

theorem two (p : Nat) :
    (Seek.Wire.step (Seek.Wire.step p)).testBit=Port.Pipe.step p.testBit := by
  funext i
  simp only [Seek.Wire.step,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,
    Port.Pipe.step,Port.Pipe.mask,Port.Pipe.head]
  rw [show 2+i=i+2 by omega,show 1+i=i+1 by omega,
    show 2+(i+2)=i+4 by omega,show 1+(i+2)=i+3 by omega,
    show 2+(i+1)=i+3 by omega,show 1+(i+1)=i+2 by omega]
  exact (show ∀a b c d e : Bool,
    ((e ^^ (d || c)) ^^ ((d ^^ (c || b)) || (c ^^ (b || a))))=
      (e ^^ Use.Carry.gate (b || a) c d) by decide) _ _ _ _ _

theorem advance (p i : Nat) :
    (Seek.Wire.advance p (2*i)).testBit=Port.Pipe.tail p.testBit i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ,Seek.Wire.advance,Seek.Wire.advance,two,ih,Port.Pipe.tail]

set_option maxHeartbeats 1000000 in
theorem table : ∀l x y a : Bool,∀i : Fin 8,
    let r : Packet := ⟨l,x,y,a⟩
    Port.Pipe.head (Seek.Wire.advance (code r) (2*i.val)).testBit 0=slot r i.val := by
  decide +kernel

theorem packet (r : Packet) (j : Nat) (u : j<8) :
    Port.Pipe.packet (raw r) j=slot r j := by
  rw [Port.Pipe.packet,raw,←advance]
  exact table r.u r.x r.y r.z ⟨j,u⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Segment
