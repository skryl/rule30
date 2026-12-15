import Rule30.ForwardLoomOffsetCommon
import Rule30.ForwardLoomPhaseErase

/-! Erasing the high head of the unmarked generated data
command can either suppress or create the later physical alarm. -/
namespace Rule30.SparseTag.Offset
open ForwardLoom.Scale (detector)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue (launch)

variable (d m n : Nat)

def altered : Row := fun i => edit d m n true (i+↑(station d m n).ticks)

theorem rightmost :
    Rightmost (altered d m n) ((clock d m n true).row (Select.age d (central (m+n))))
      ((clock d m n true).tap (Select.address d (central (m+n))+1)) := by
  have h (i : Int) : (clock d m n true).row (Select.age d (central (m+n))) i=
      run (start d m n true) (station d m n).ticks (i+↑(station d m n).ticks) := by
    rw [Clock.row,Ruler.frame,(actual d m n true).1]
    rfl
  have a := (actual d m n true).2.1
  constructor
  · rw [altered,h,a]
    exact (single ..).mpr rfl
  intro i hi
  rw [altered,h]
  exact Classical.byContradiction fun e => by
    have := (single ..).mp e
    omega

theorem noHigh (h : chosen m n) (i : Nat) (v : Bits) :
    (clock d m n true).parse (altered d m n) i (true::v)=false := by
  have a : (clock d m n true).E+Select.age d (central (m+n))=
      launch (Select.address d (central (m+n))) (Select.payload (central (m+n)) true) :=
    by
      change launch 0 (Select.raw d (fields m n) true)+_= _
      rw [center m n h]
      exact Select.arrival ..
  rw [Select.payload] at a
  exact Clock.erased a (rightmost d m n) i v


open ForwardLoom.Balance (changed neighbor)

variable (b : Bool)

def priorRow := run (start d m n b) (ticks (size d (m+n))-1)
def neighborRow := changed (priorRow d m n b) (site (size d (m+n)))

theorem preceding : step (priorRow d m n b)=run (start d m n b) (station d m n).ticks := by
  have a : 0<Select.age d (central (m+n)) := Nat.lt_of_le_of_lt (Nat.zero_le _) (lower d m n b)
  have e : 0<(station d m n).ticks := Nat.mul_pos (clock d m n b).positive a
  rw [(common d m n).2.2.2.1] at e ⊢
  rw [priorRow,←run,show (ticks (size d (m+n))-1).succ=ticks (size d (m+n)) by omega]

theorem neighborEffect :
    detector.eventually (neighborRow d m n b) ↔ Reaches (CTS.initial program (raw d m n (!b))) := by
  have e : ¬detector.fires (priorRow d m n b) := by
    apply (actual d m n b).2.2.2
    rw [(common d m n).2.2.2.1];omega
  have f : 1<site (size d (m+n)) := by unfold site;omega
  rw [neighborRow,ForwardLoom.Balance.subsequent _ (ForwardLoom.Balance.dark _ f e),
    ←(common d m n).2.2.2.2.1,
    ForwardLoom.Balance.shifted (station d m n) (entry d m n b) _ (preceding d m n b),←edit,
    swapped]

theorem neighborOnly (i : Int) :
    neighborRow d m n b i≠priorRow d m n b i ↔
      i=neighbor (priorRow d m n b) (site (size d (m+n))) :=
  ForwardLoom.Balance.single ..

end Rule30.SparseTag.Offset
