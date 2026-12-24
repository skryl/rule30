import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortAction

/-! Starting at an arbitrary site, consume four cells in
two ticks. The output itself is the next incoming control.
The entire unread half-row evolves independently of that
control by a fixed sliding rule. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Pipe
open Use (cell)

abbrev Stream := Nat → Bool

structure Packet where
  u : Bool
  x : Bool
  y : Bool
  z : Bool
deriving DecidableEq

def apply (c : Bool) (p : Packet) :=
  p.z ^^ Use.Carry.gate (p.u || c) p.x p.y

def mask (p : Packet) := Use.Carry.gate (p.x || p.u) p.y p.z

def head (v : Stream) (n : Nat) : Packet := ⟨v n,v (n+1),v (n+2),v (n+3)⟩

def step (v : Stream) : Stream := fun n => v (n+4) ^^ mask (head v n)

def tape (a : Row) (t d : Nat) : Stream := fun i => cell a t (d+i+1)

theorem gate (a : Row) (t d : Nat) :
    cell a (t+2) (d+4)=apply (cell a t d) (head (tape a t d) 0) := by
  have h : Use.Carry.Has a t d (cell a t (d+1)) (cell a t (d+2))
      (cell a t (d+3)) (cell a t (d+4)) := ⟨rfl,rfl,rfl,rfl⟩
  exact Port.operation h

theorem move (a : Row) (t d : Nat) :
    tape a (t+2) (d+4)=step (tape a t d) := by
  funext n
  have h : Use.Carry.Has a t (d+n+1) (cell a t (d+n+2)) (cell a t (d+n+3))
      (cell a t (d+n+4)) (cell a t (d+n+5)) := ⟨rfl,rfl,rfl,rfl⟩
  have e := Port.operation h
  dsimp only [tape,step,mask,head]
  rw [show d+4+n+1=d+n+5 by omega,show d+(n+4)+1=d+n+5 by omega,
    show d+(n+1)+1=d+n+2 by omega,show d+(n+2)+1=d+n+3 by omega,
    show d+(n+3)+1=d+n+4 by omega]
  exact e

def memory (a : Row) (t d n : Nat) := tape a (t+2*n) (d+4*n)

def carry (a : Row) (t d n : Nat) := cell a (t+2*n) (d+4*n)

theorem update (a : Row) (t d n : Nat) :
    memory a t d (n+1)=step (memory a t d n) ∧
    carry a t d (n+1)=apply (carry a t d n) (head (memory a t d n) 0) := by
  rw [memory,carry,Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc]
  exact ⟨move a _ _,gate a _ _⟩

theorem location (a : Row) (t d n : Nat) :
    carry a t d n=Rule30.run a (t+2*n) (↑t+atDepth d-2*↑n) := by
  rw [carry,cell,Bridge.site]
  congr 1;unfold atDepth;omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Pipe
