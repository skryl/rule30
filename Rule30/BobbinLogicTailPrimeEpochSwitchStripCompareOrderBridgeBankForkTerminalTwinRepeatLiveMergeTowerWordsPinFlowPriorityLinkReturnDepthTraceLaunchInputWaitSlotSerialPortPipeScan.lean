import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortPipeCompile

/-! Every state of the physical scan carries the exact
encoding of the unconsumed logical packets. This remains
true even for an unbounded input stream. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Pipe
open Use (cell)

def run (c : Bool) (p : Program) : Nat → Bool
  | 0 => c
  | n+1 => apply (run c p n) (p n)

def Stores (a : Row) (t d : Nat) (p : Program) (m : Nat) :=
  ∀j : Nat,j<m → packet (tape a t d) j=p j

def Ready (a : Row) (t d : Nat) (p : Program) (m n : Nat) :=
  carry a t d n=run (cell a t d) p n ∧
  Same (memory a t d n) (finite (fun j => p (n+j)) (m-n)) (4*(m-n))

theorem unread (a : Row) (t d n : Nat) :
    memory a t d n=tail (tape a t d) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [(update a t d n).1,ih,tail]

theorem all (a : Row) (t d n : Nat) :
    let p := packet (tape a t d)
    memory a t d n=compile (fun j => p (n+j)) ∧
    carry a t d n=run (cell a t d) p n := by
  dsimp only
  constructor
  · rw [unread,←suffix,decode]
  induction n with
  | zero => rfl
  | succ n ih => rw [(update a t d n).2,ih,unread,run,packet]

variable {a : Row} {t d m n : Nat} {p : Program} (s : Stores a t d p m)
include s

theorem read (l : n<m) : head (memory a t d n) 0=p n := by
  rw [unread];exact s n l

theorem restAt (l : n≤m) : Ready a t d p m n := by
  constructor
  · induction n with
    | zero => rfl
    | succ n ih => rw [(update a t d n).2,ih (by omega),read s (by omega),run]
  apply (length _).mpr
  intro i u
  rw [unread,shift,s _ (by omega),finiteCorrect _ _ _ u]

theorem writes (l : n<m) :
    carry a t d (n+1)=apply (carry a t d n) (p n) ∧
    Ready a t d p m (n+1) := by
  rw [(update a t d n).2,read s l]
  exact ⟨rfl,restAt s l⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Pipe
