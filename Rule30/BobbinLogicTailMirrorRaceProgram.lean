import Rule30.BobbinLogicTailMirrorRaceRead

/-! Signal words are separate even in the raw binary source.
Each consumes only its own delay parameter. The marker prefix
carrying the successor state consumes neither one. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Release.Race
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def markBits (w : Tape) := w.flatMap Gate.slot
def signalA (n : Nat) := (left n).flatMap Gate.slot
def signalB (m : Nat) := Energy.literal 4 (right m)

theorem separate (w : Tape) (n m : Nat) :
    scan 0 (markBits w++signalA n++signalB m)=start w n m := by
  have e : markBits w++signalA n++signalB m=tape w n m := by
    simp only [tape,start,Energy.literal,markBits,signalA,signalB,
      List.flatMap_append,List.append_assoc]
  rw [e,tape,Energy.install]
  rfl

def program (s : State) (n m : Nat) :=
  markBits (data s)++signalA (idleAge n)++signalB (idleAge m)

theorem raw (s : State) (n : Nat) :
    let w := program s n n
    read w (stamp w (3*(idleAge n+1)+4))=s := by
  dsimp only
  rw [Fifo.exact,program,separate]
  exact launch s n

theorem gate (s : State) (n m : Nat) :
    (∃t,line source (program s n m) t=[]) ↔ n=m ∧ drains s := by
  rw [Fifo.halt,program,separate]
  by_cases e : n=m
  · subst m
    rw [Depth.drop _ (3*(idleAge n+1)+4),launch]
    simp
  exact iff_of_false (unequal (legal s) (active s) _ _ (by unfold idleAge;omega))
    (fun g => e g.1)

theorem binary (w : Word) (n m : Nat) :
    (∃t,line source (program (scan 0 w) n m) t=[]) ↔
      n=m ∧ ∃t,line source w t=[] := by
  rw [gate,Fifo.halt]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Release.Race
