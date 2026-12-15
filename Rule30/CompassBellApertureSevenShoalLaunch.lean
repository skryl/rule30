import Rule30.CompassBellApertureSevenShoalWall
import Rule30.CompassBellApertureSevenShoreRead
import Rule30.DrainUnique

/-!
Compile command sequences to the same finite binary table. The first
command begins at site 1 after translation, and all later commands
appear on the unedited physical trajectory.
-/
namespace Rule30.Watched.Control.Seven.Edge.Shoal
open Well (scanner)
open Tag (Bits)

def shift (s : Row) : Row := fun i => s (i-1)

theorem moved (s : Row) (t : Nat) : run (shift s) t=shift (run s t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih,run]
    funext i
    simp only [step,shift,show i+1-1=i-1+1 by omega]

theorem sight (s : Row) : (detector control).fires (shift s) ↔ alarm.fires s := by
  rw [firing,Watched.alarm_iff]
  change ((!s 0 && (s 1 || !s 2))=true ∧ s 1=true) ↔ _
  cases s 0 <;> cases s 1 <;> simp

theorem seen (s : Row) : (detector control).eventually (shift s) ↔ alarm.eventually s := by
  apply exists_congr
  intro t
  rw [moved,sight]

def length (cs : List Nat) := span (plan cs)
def extent (cs : List Nat) (x : Nat) := length cs+6+x.log2
def installed (cs : List Nat) (x : Nat) := shift (launch cs x)

theorem fit (cs : List Nat) (x : Nat) (e : (plan cs).length%2=0) :
    Window control 0 (installed cs x) (length cs) (extent cs x) := by
  refine ⟨by unfold extent;omega,?_,?_⟩
  · intro i l
    have f := Control.fixed (plan cs) e (1-i).toNat
    rw [installed,shift,show i-↑(length cs)-1= -↑((1-i).toNat+span (plan cs)) by
      unfold length;omega,launch,Control.left,f]
    change ground 0 (1-i).toNat=ground 0 ((0+1-i)%155).toNat
    rw [show ((0+1-i)%155).toNat=(1-i).toNat%155 by omega,modGround]
  intro i l
  unfold extent at l
  rw [installed,shift,show i-1=1+↑(i-2).toNat by omega,launch,Control.right]
  exact Watched.short x _ (by omega)

abbrev table := scanner (machine control)
abbrev target := table.target
def input (k : Nat) (cs : List Nat) (x : Nat) : Bits :=
  table.encode (board k (extent cs x) (labels 0) (line control (installed cs x) (length cs)))
def start (v : Bits) := CTS.initial table.program v
def states (v : Bits) := iterateSource CTS.next (start v)
def reaches (v : Bits) := Halts CTS.next table.Mark (start v)
def empty (v : Bits) := Halts CTS.next CTS.halted (Drain.initial target v)

theorem compilation (v : Bits) : reaches v ↔ empty v := Drain.exhaustion target v

theorem initial (k : Nat) (cs : List Nat) (x : Nat) :
    start (input k cs x)=Stable (machine control) 0 (installed cs x) (length cs) (extent cs x) k :=
  (table.initial _).symm

structure Legal (k : Nat) (cs : List Nat) (x : Nat) : Prop where
  paired : (plan cs).length%2=0
  large : extent cs x≤2^k

variable {k : Nat} {cs : List Nat} {x : Nat}

theorem Legal.physical (u : Legal k cs x) :
    reaches (input k cs x) ↔ alarm.eventually (launch cs x) := by
  rw [reaches,initial]
  exact ((fit _ _ u.paired).correspondence u.large).trans (seen _)

theorem Legal.correct (u : Legal k cs x) :
    reaches (input k cs x) ↔ Halts advance finished (cs,x) :=
  u.physical.trans (Control.correct cs x)

theorem Legal.exhaustion (u : Legal k cs x) :
    empty (input k cs x) ↔ Halts advance finished (cs,x) :=
  (compilation _).symm.trans u.correct

end Rule30.Watched.Control.Seven.Edge.Shoal
