import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineDualSegmentCommon

/-! At each instruction the next literal record is present and the entire unread word is still encoded. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Segment
open Port.Pipe (Packet)

open Use (cell)

def carry (z : Row) (t d n : Nat) := Port.Pipe.carry z t d (8*n)

def earlyValue (z : Row) (t d n : Nat) := Port.Pipe.carry z t d (8*n+2)

def memory (z : Row) (t d n : Nat) := Port.Pipe.memory z t d (8*n)

def Holds (z : Row) (t d : Nat) (e : Bool) (p : Port.Pipe.Program) (m : Nat) :=
  cell z t d=e ∧ Port.Pipe.Same (Port.Pipe.tape z t d) (codeOf p) (32*m)

def Stage (z : Row) (t d : Nat) (e : Bool) (p : Port.Pipe.Program) (m n : Nat) :=
  carry z t d n=result e p n ∧
  Port.Pipe.Same (memory z t d n) (codeOf (skip p n)) (32*(m-n))

def Operation (z : Row) (t d : Nat) (p : Port.Pipe.Program) (n : Nat) :=
  Port.Pipe.head (memory z t d n) 0=idle ∧
  Port.Pipe.head (memory z t d n) 4=p n ∧
  earlyValue z t d n=update (carry z t d n) (p n) ∧
  carry z t d (n+1)=earlyValue z t d n

def Run (z : Row) (t d : Nat) (e : Bool) (p : Port.Pipe.Program) (m : Nat) :=
  (∀n : Nat,n≤m → Stage z t d e p m n) ∧
  (∀n : Nat,n<m → Operation z t d p n)

variable {z : Row} {t d m : Nat} {e : Bool} {p : Port.Pipe.Program}
variable (s : Holds z t d e p m)
include s

theorem stores : Port.Pipe.Stores z t d (expand p) (8*m) := by
  have g := s.2
  rw [show 32*m=4*(8*m) by omega,Port.Pipe.length] at g
  intro i l
  rw [g i l,codeOf,Port.Pipe.compiled]

theorem stage (n : Nat) (l : n≤m) : Stage z t d e p m n := by
  have h := (Port.Pipe.restAt (stores s) (n:=8*n) (by omega)).1
  rw [s.1,atStart] at h
  refine ⟨h,?_⟩
  rw [show 32*(m-n)=4*(8*(m-n)) by omega]
  apply (Port.Pipe.length _).mpr
  intro i u
  rw [memory,Port.Pipe.unread,Port.Pipe.shift,stores s _ (by omega),
    codeOf,Port.Pipe.compiled,shift]

theorem operation (n : Nat) (l : n<m) : Operation z t d p n := by
  have g := stage s n (by omega)
  have a := (Port.Pipe.restAt (stores s) (n:=8*n+2) (by omega)).1
  rw [s.1,early] at a
  rw [Operation,Port.Pipe.aligned g.2 0 (by omega),Port.Pipe.aligned g.2 4 (by omega),
    (data _).1,(data _).2,skip,Nat.add_zero,g.1,(stage s _ l).1,earlyValue,a,result]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem physical : Run z t d e p m := ⟨stage s,operation s⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Dual.Segment
