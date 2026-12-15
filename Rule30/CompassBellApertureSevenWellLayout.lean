import Rule30.CompassBellApertureSevenWellLine

/-!
Two contiguous tags delimit the live word. An isolated tag
travels with the probe. Data before the pair may be arbitrary
and are updated in the same scan.
-/
namespace Rule30.Watched.Control.Seven.Edge.Well
open Tag Token
open Scan (binary Digit Line bit tag lag)

abbrev Past := Nat → Bool

def line (r : Nat) (p : Past) (t : Time) (x : Nat) : Line := fun i =>
  if i<r then binary (p i) false
  else if i=r then binary false true
  else if i=r+1 then binary (Seven.clock t.val) true
  else info x (i-(r+2))

variable (r : Nat) (p : Past) (t : Time) (x : Nat)

theorem atTag : line r p t x r=binary false true := by simp [line]

theorem atClock : line r p t x (r+1)=binary (Seven.clock t.val) true := by simp [line,show ¬r+1<r by omega]

theorem atData (i : Nat) : line r p t x (r+2+i)=info x i := by
  rw [line,if_neg (by omega),if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left]

def firstDigit (i : Nat) :=
  let z := line r p t x
  localRule (bit (lag z 2 i)) (bit (lag z 1 i)) (bit (z i))

def oldData (t : Time) (r : Nat) (p : Past) :=
  cells r (fun i => copyTo t (binary (p i) false))

def pair (t : Time) := [copyTo t (binary false true),copyTo t (binary (Seven.clock t.val) true)]

theorem assembled (n : Nat) :
    cells (r+2+n) (fun i => copyTo t (line r p t x i))=
      oldData t r p++pair t++words t n x := by
  rw [splitCells,splitCells]
  have l : cells r (fun i => copyTo t (line r p t x i))=oldData t r p := by
    apply cellsEq
    intro i h
    rw [line,if_pos h]
  rw [l]
  simp only [atData]
  have y : cells 2 (fun i => copyTo t (line r p t x (r+i)))=pair t := by
    rw [longer,longer,Nat.add_zero,atTag,atClock]
    rfl
  rw [y]
  rfl

theorem clockNext : Seven.clock (t+1).val=Seven.clock (t.val+1) := by
  rw [Seven.clock,Seven.clock,Fin.val_add,show (1:Time).val=1 by rfl,
    show (t.val+1)%560%7=(t.val+1)%7 by omega]

def updated (t : Time) (x : Nat) := tick (Seven.clock t.val) x

theorem localBit (i : Nat) : firstDigit r p t x (r+3+i)=(updated t x).testBit i := by
  rw [firstDigit,lag,lag,if_pos (by omega),if_pos (by omega),
    show r+3+i-1=r+2+i by omega,show r+3+i=r+2+(i+1) by omega,atData,atData,
    info,info,(Scan.read _ _).1,(Scan.read _ _).1,updated]
  cases i with
  | zero =>
    rw [show r+2+(0+1)-2=r+1 by omega,atClock,(Scan.read _ _).1,tick_zero]
  | succ i =>
    rw [show r+2+(i+1+1)-2=r+2+i by omega,atData,info,(Scan.read _ _).1,tick_next]

variable (σ : Scheme)

private theorem liveCell (i : Nat) : result σ t (line r p t x) i =
    cell σ.gate t (lag (line r p t x) 2 i) (lag (line r p t x) 1 i) (line r p t x i) := rfl

theorem retired : Via σ none 1
    (parts (r+1) (result σ t (line r p t x))) 1
    (oldData (t+1) (r+1) (firstDigit r p t x)) := by
  have f : parts (r+1) (result σ t (line r p t x))=
      cells (r+1) (fun i => datum (t+1) (binary (firstDigit r p t x i) false)) := by
    apply congr
    intro i u
    have l : tag (lag (line r p t x) 1 i)=false := by
      rw [lag]
      split
      · rw [line,if_pos (by omega),(Scan.read _ _).2]
      rfl
    rw [liveCell,cell]
    simp only [l,Bool.false_eq_true,if_false]
    rfl
  rw [f]
  exact strand _ _ _ (fun i => binary (firstDigit r p t x i) false)

theorem pairStep :
    result σ t (line r p t x) (r+1)++result σ t (line r p t x) (r+2)=
    [start (t+1) false,start (t+1) (Seven.clock (t+1).val)]++
    (if reload t then literals (t+1) (command σ.gate t) else []) := by
  rw [liveCell,liveCell,lag,lag,lag,lag,if_pos (show 1≤r+1 by omega),
    if_pos (show 2≤r+2 by omega),if_pos (show 1≤r+2 by omega),
    show r+2-2=r by omega,show r+1-1=r by omega,show r+2-1=r+1 by omega,
    atTag,atClock,show line r p t x (r+2)=info x 0 from atData _ _ _ _ 0,
    clockNext]
  have u : tag (info x 0)=false := (Scan.read _ _).2
  simp only [cell,(Scan.read _ _).2,u,Bool.false_eq_true,if_false,if_true]
  split
  · rename_i h
    have z : Seven.clock (t.val+1)=false := by
      rw [reload,decide_eq_true_eq] at h
      rcases h with k|k <;> rw [k] <;> rfl
    rw [z,List.append_nil]
  rfl

end Rule30.Watched.Control.Seven.Edge.Well
