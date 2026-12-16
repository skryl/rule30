import Rule30.PentaTempoSlot
import Rule30.PentaIndex

/-! The directory has a branch-independent cost when all its leaves
have the same width. -/
namespace Rule30.Penta.Tempo
set_option Elab.async false

theorem slotsWidth (b : Bool) (w : Tape) :
    (w.flatMap (slot b)).length=191*w.length := by
  induction w with
  | nil => rfl
  | cons r w ih =>
    rw [List.flatMap_cons,List.length_append,ih,slotWidth,List.length_cons,Nat.mul_succ,
      Nat.add_comm]

theorem slotsRun (P : Tape) (b q : Bool) (w : Tape) :
    Flow P (signal q) (signal q) (w.flatMap (slot b)) (if q=b then w else [])
      (1690*w.length) := by
  induction w with
  | nil =>
    simpa only [ite_self,List.length_nil,Nat.mul_zero] using Flow.blank P (signal q)
  | cons r w ih =>
    have g := (slotRun P b q r).join ih
    rw [List.flatMap_cons,List.length_cons,Nat.mul_succ,Nat.add_comm]
    split <;> rename_i e
    · rw [if_pos e,if_pos e] at g;exact g
    rw [if_neg e,if_neg e] at g;exact g

def fork (u v : Tape) := u.flatMap (slot false)++v.flatMap (slot true)

theorem forkWidth (u v : Tape) :
    (fork u v).length=191*u.length+191*v.length := by
  rw [fork,List.length_append,slotsWidth,slotsWidth]

theorem forkRun (P : Tape) (q : Bool) (u v : Tape) :
    Flow P (signal q) (signal q) (fork u v) (if q then v else u)
      (1690*u.length+1690*v.length) := by
  have g := (slotsRun P false q u).join (slotsRun P true q v)
  cases q
  · simpa only [fork,↓reduceIte,Bool.false_eq_true,List.append_nil] using g
  exact g

def tree : Nat → (List Bool → Tape) → Tape
  | 0,f => f []
  | d+1,f => fork (tree d fun y => f (false::y)) (tree d fun y => f (true::y))

def treeWidth (n : Nat) : Nat → Nat
  | 0 => n
  | d+1 => 382*treeWidth n d

def treeCost (n : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => 3380*treeWidth n d+treeCost n d

theorem treeLen (n d : Nat) (f : List Bool → Tape) (h : ∀w,(f w).length=n) :
    (tree d f).length=treeWidth n d := by
  induction d generalizing f with
  | zero => exact h []
  | succ d ih =>
    rw [tree,forkWidth,ih _ (fun _=>h _),ih _ (fun _=>h _),treeWidth]
    omega

theorem treeRun (P : Tape) (n : Nat) (w : List Bool) (f : List Bool → Tape)
    (h : ∀y,(f y).length=n) :
    Flow P (path w) (path w) (tree w.length f) (f w) (treeCost n w.length) := by
  induction w generalizing f with
  | nil => exact Flow.stop _ _
  | cons q w ih =>
    let a (b : Bool) := tree w.length (fun y => f (b::y))
    have len (b : Bool) : (a b).length=treeWidth n w.length :=
      treeLen _ _ _ (fun _ => h _)
    have x := forkRun P q (a false) (a true)
    rw [len,len,show (if q then a true else a false)=a q by cases q <;> rfl] at x
    have t := x.follow (ih (fun y=>f (q::y)) (fun _ => h _))
    rw [List.length_cons,treeCost,show 3380*treeWidth n w.length=
      1690*treeWidth n w.length+1690*treeWidth n w.length by omega]
    exact t

end Rule30.Penta.Tempo
