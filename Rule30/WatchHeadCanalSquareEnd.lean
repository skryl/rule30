import Rule30.WatchHeadCanalSquareOpen

/-! Dropping the E terminator changes the age by a fixed power
of two. A multiple of this difference complements the column. -/
namespace Rule30.SparseTag.Square.Pivot
open Rotor.Front.Pair.Compass.Queue (launch formula aligned)
open Rotor.Front.Pair.Compass.Queue renaming body → digit, append → concatenate

open Octet (hole)
def bit (n : Nat) := 3*(size n-14)+31
def jump (n : Nat) := 2^(bit n)
def turns (n : Nat) := 2^(address n+1-bit n)

variable (n i : Nat)

theorem enough : bit n+6≤address n := by
  have e : 14≤size n := by unfold size;omega
  simp only [address,index,bit];omega

theorem factorization : turns n*jump n=(column n).half := by
  have := enough n
  rw [turns,jump,←Nat.pow_add,Nat.sub_add_cancel (by omega)]
  rfl

theorem endGap : launch 0 (closedWord n i)=launch 0 (missing n i)+jump n := by
  rw [formula,formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul,closedWord,missing,
    concatenate,concatenate,prefixLength,show digit (frame none)=digit (hole false)+2^31 by decide,
    Nat.mul_add,jump,bit,Nat.pow_add]
  omega

def atPhaseIndex (n r : Nat) (w : Bits) := (column n).value (r+(launch 0 w+age n))
def mark (n r : Nat) := atPhaseIndex n r (intact n)
def exposedAt (n r i : Nat) :=
  atPhaseIndex n r (defect n i false) || atPhaseIndex n r (defect n i true)
def stagePhase (n j : Nat) :=
  phase n+(column n).half+(turns n-j)*jump n

theorem firstPhase (w : Bits) :
    atPhaseIndex n (stagePhase n 0) w=signed n w := by
  rw [stagePhase,Nat.sub_zero,factorization,atPhaseIndex,signed,
    Nat.add_assoc (phase n) (column n).half,← Cable.Octet.Column.interval,
    Nat.add_right_comm,(column n).period]

theorem lastPhase : mark n (stagePhase n (turns n))=false := by
  rw [mark,stagePhase,Nat.sub_self,Nat.zero_mul,Nat.add_zero,atPhaseIndex,
    Nat.add_right_comm,(column n).opposite,←signed,high];rfl

theorem shift {j : Nat} (l : j<turns n) :
    atPhaseIndex n (stagePhase n j) (missing n i)=
      atPhaseIndex n (stagePhase n (j+1)) (closedWord n i) := by
  have q : stagePhase n j=stagePhase n (j+1)+jump n := by
    rw [stagePhase,stagePhase,show turns n-j=turns n-(j+1)+1 by omega,Nat.succ_mul,
      Nat.add_assoc];omega
  rw [atPhaseIndex,atPhaseIndex,q,endGap];exact congrArg (column n).value (by omega)

theorem openMark {j : Nat} (l : j<turns n) :
    atPhaseIndex n (stagePhase n j) (missing n n)=mark n (stagePhase n (j+1)) := by
  rw [shift n n l,closedEq,if_neg (Nat.lt_irrefl _)];rfl

end Rule30.SparseTag.Square.Pivot
