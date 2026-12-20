import Rule30.LampStopPlate

/-! The encoder uses one fixed-width block per selected symbol.
It never computes the scanning bit. The two measures of the same
packet are prepared by cancelling pairs of permutations. -/
namespace Rule30.LampStop.Plate
open Packet TritLatch DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2600000

def enable (b : Bool) : Fin 3 := if b then 0 else 1
def twice (b : Bool) : Commands := [enable b,enable b]
def card (b : Option Bool) := twice (b==some false)++twice (b==some true)
def pack (w : Word) : Nat → Commands
  | 0 => []
  | n+1 => card w.head? ++ pack w.tail n
def paint (i : Bool) : Commands := if i then [0,1] else [1,0]
def label (i : Bool) (s : Fin 3) := trit.execute s (paint i)
def high (i : Bool) (s : Fin 3) := if s=2 then !i else i
def capacity (P : Word) := P.length+1
def pitch (P : Word) := 4*capacity P+9
def block (P : Word) (i b : Bool) :=
  paint i ++ (pack (Track.emit P b) (capacity P) ++ (paint (!i) ++ select i b))
def program (P : Word) (i : Bool) : Word → Commands
  | [] => []
  | b::w => block P i b ++ program P (!i) w
def terminate : Commands := [1,2,0,1]
def loader (P : Word) : Loader := fun w => (2,program P false w++terminate)
def code (P : Word) := encoding (loader P)
def width (P : Word) (l : Nat) := pitch P*l+4
def date (P : Word) (l : Nat) := 216*width P l+21

theorem twiceSize (b : Bool) : (twice b).length=2 := rfl
theorem cardSize (b : Option Bool) : (card b).length=4 := rfl
theorem packSize (w : Word) (n : Nat) : (pack w n).length=4*n := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => rw [pack,List.length_append,cardSize,ih];omega

theorem paintSize (i : Bool) : (paint i).length=2 := by cases i <;> rfl
theorem blockSize (P : Word) (i b : Bool) : (block P i b).length=pitch P := by
  simp only [block,List.length_append,paintSize,packSize,size,pitch];omega

theorem length (P : Word) (i : Bool) (w : Word) : (program P i w).length=pitch P*w.length := by
  induction w generalizing i with
  | nil => simp [program]
  | cons b w ih =>
    rw [program,List.length_append,blockSize,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem full (P w : Word) : (loader P w).2.length=width P w.length := by
  simp only [loader,List.length_append,length];rfl

theorem twiceActs (s : Fin 3) (b : Bool) : trit.execute s (twice b)=s := by
  decide +revert +kernel

theorem cardActs (s : Fin 3) (b : Option Bool) : trit.execute s (card b)=s := by
  rw [card,Machine.execute_append,twiceActs,twiceActs]

theorem packActs (s : Fin 3) (w : Word) (n : Nat) : trit.execute s (pack w n)=s := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => rw [pack,Machine.execute_append,cardActs,ih]

theorem color : ∀ i : Bool,∀ s : Fin 3,high i (label i s)=phase i s ∧
    trit.execute (label i s) (paint (!i))=s := by decide +kernel

theorem blockActs (P : Word) (s : Fin 3) (i b : Bool) :
    trit.execute s (block P i b)=next i b s := by
  rw [block,Machine.execute_append,Machine.execute_append,packActs,←label,Machine.execute_append,
    (color _ _).2]
  rfl

theorem acts (P : Word) (s : Fin 3) (i : Bool) (w : Word) :
    trit.execute s (program P i w)=scan i s w := by
  induction w generalizing i s with
  | nil => rfl
  | cons b w ih => rw [program,Machine.execute_append,blockActs,ih,scan]

theorem classify : ∀ s : Fin 3,trit.execute s terminate=stateBit (decide (s=2)) := by
  decide +kernel

theorem train (P w : Word) (t : Nat) :
    pulse.fires (run ((code P).row w) t) ↔ date P w.length≤t ∧
      (t-date P w.length)%17=0 ∧ clear w := by
  have q : trit.execute (loader P w).1 (loader P w).2=stateBit (decide (scan false 2 w=2)) := by
    simp only [loader,Machine.execute_append,acts,classify]
  have a := activated (loader P) w _ q t
  rw [full,decide_eq_true_eq,silent,eq_self,true_and] at a
  exact a

theorem detects (P w : Word) : pulse.eventually ((code P).row w) ↔ clear w := by
  constructor
  · rintro ⟨t,h⟩
    exact ((train _ _ _).mp h).2.2
  exact fun h => ⟨_,(train _ _ _).mpr ⟨Nat.le_refl _,by simp,h⟩⟩

theorem common (P w v : Word) (e : w.length=v.length) (j : Int)
    (l : j≤ -↑(216*width P w.length:Nat)) : (code P).row w j=(code P).row v j := by
  apply independent (f:=loader P)
  · rw [full,full,e]
  rw [full];exact l

end Rule30.LampStop.Plate
