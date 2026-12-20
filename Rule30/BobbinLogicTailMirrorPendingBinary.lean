import Rule30.BobbinLogicTailMirrorPendingAdd

/-! No input promise, arithmetic oracle or common date is supplied.
The two copies of the first addend may be independent. The model
checks their agreement while calculating the sum. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Release.Race.Pending.Add
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def block (s : State) (k : Nat) := markBits (field (Race.data s) k)
def operand (n : Nat) := signalA (idleAge n)
def check (m : Nat) := markBits (Pending.right (idleAge m))
def total (h : Nat) := signalB (extra h)
def input (s : State) (k n m h : Nat) :=
  block s k++operand n++check m++total h

theorem installed (s : State) (k n m h : Nat) :
    scan 0 (input s k n m h)=initial (Race.data s) k n m h := by
  have t : input s k n m h=Energy.literal 4 (initial (Race.data s) k n m h).ones := by
    simp only [input,block,operand,check,total,markBits,signalA,signalB,Energy.literal,
      initial,pending,Race.right,List.flatMap_append,List.append_assoc]
  rw [t,Energy.install]
  rfl

theorem sourceGate (s : State) (k n m h : Nat) :
    (∃t,line source (block s k++operand n++check m++total h) t=[]) ↔
      n=m ∧ n+k=h ∧ drains s := by
  rw [Fifo.halt,←input,installed,gate]

theorem snapshot (s : State) (k n : Nat) :
    let v := input s k n n (n+k)
    read v (stamp v (15*n+15*k+29))=s := by
  dsimp only
  rw [Fifo.exact,installed,launch]

/-- Supply n and k independently, the target h independently, and
an arbitrary continuation. The source itself performs both checks. -/
theorem binary (w : Word) (k n h : Nat) :
    (∃t,line source (block (scan 0 w) k++(operand n++check n)++total h) t=[]) ↔
      n+k=h ∧ ∃t,line source w t=[] := by
  rw [←List.append_assoc,sourceGate,Fifo.halt]
  simp

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Release.Race.Pending.Add
