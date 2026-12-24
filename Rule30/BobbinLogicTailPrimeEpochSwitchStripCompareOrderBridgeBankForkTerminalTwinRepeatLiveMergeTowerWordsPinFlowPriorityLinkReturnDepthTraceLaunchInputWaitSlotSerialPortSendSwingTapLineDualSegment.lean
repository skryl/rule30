import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualWords
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWirePacked

/-! A four-bit instruction reads the preceding answer and an independent literal record. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Segment
open Port.Pipe (Packet)

def accepts (r : Packet) := !r.u && (r.x == r.y)

def update (e : Bool) (r : Packet) := r.z ^^ (e && accepts r)

def idle : Packet := ⟨false,false,false,false⟩

def adjust (r : Packet) : Packet := ⟨r.u,r.x,r.y,r.z ^^ (r.u && (r.x == r.y))⟩

def slot (r : Packet) : Port.Pipe.Program
  | 0 => idle
  | 1 => adjust r
  | 3 => ⟨false,true,true,true⟩
  | 7 => ⟨false,false,false,true⟩
  | _ => ⟨false,true,true,false⟩

def expand (p : Port.Pipe.Program) : Port.Pipe.Program := fun j => slot (p (j/8)) (j%8)

def result (e : Bool) (p : Port.Pipe.Program) : Nat → Bool
  | 0 => e
  | n+1 => update (result e p n) (p n)

theorem slotAt (p : Port.Pipe.Program) (n i : Nat) (l : i<8) :
    expand p (8*n+i)=slot (p n) i := by
  rw [expand,show (8*n+i)/8=n by omega,show (8*n+i)%8=i by omega]

theorem logical (e : Bool) (r : Packet) :
    Port.Pipe.run e (slot r) 2=update e r ∧ Port.Pipe.run e (slot r) 8=update e r := by
  rcases r with ⟨l,x,y,a⟩
  exact (show ∀e l x y a : Bool,
    let r : Packet := ⟨l,x,y,a⟩
    Port.Pipe.run e (slot r) 2=update e r ∧ Port.Pipe.run e (slot r) 8=update e r by decide) _ _ _ _ _

theorem during (e : Bool) (p : Port.Pipe.Program) (n i : Nat) (l : i≤8) :
    Port.Pipe.run e (expand p) (8*n+i)=
      Port.Pipe.run (Port.Pipe.run e (expand p) (8*n)) (slot (p n)) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [←Nat.add_assoc,Port.Pipe.run,ih (by omega),slotAt _ _ _ (by omega),Port.Pipe.run]

theorem atStart (e : Bool) (p : Port.Pipe.Program) (n : Nat) :
    Port.Pipe.run e (expand p) (8*n)=result e p n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,during _ _ _ _ (by decide),ih,(logical _ _).2,result]

theorem early (e : Bool) (p : Port.Pipe.Program) (n : Nat) :
    Port.Pipe.run e (expand p) (8*n+2)=result e p (n+1) := by
  rw [during _ _ _ _ (by decide),atStart,(logical _ _).1,result]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Segment
