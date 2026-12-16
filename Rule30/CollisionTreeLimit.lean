import Rule30.CollisionTreePlan

/-! At most k+1 intervals in each counter. Once a zero exit
is taken no further test of that counter needs to branch.
A leaf always uses 37 long packets. -/
namespace Rule30.Collision.Tree.Ranges
open Polynomial
variable {Q : Type}

def room (x : Stack) (k : Nat) := if x.closed then 1 else k+1

theorem positive (x : Stack) (k : Nat) : 1≤room x k := by
  unfold room
  split <;> omega

theorem larger (x : Stack) (k : Nat) : room x k≤room x (k+1) := by
  unfold room
  split <;> omega

theorem frontier (x y : Stack) (k : Nat) (a b : Stack → List Entry)
    (u : ∀z,(a z).length≤room z k * room y k)
    (v : ∀z,(b z).length≤room z k * room y k) :
    (debit x a b).length≤room x (k+1) * room y (k+1) := by
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (larger y k))
  rw [debit]
  split
  · exact Nat.le_trans (u _) (Nat.mul_le_mul_right _ (larger x k))
  split
  · exact Nat.le_trans (v _) (Nat.mul_le_mul_right _ (larger x k))
  rename_i h
  have c : room x (k+1)=room x.high k+room x.low k := by
    simp [room,h,Stack.high,Stack.low]
  rw [List.length_append,c,Nat.add_mul]
  exact Nat.add_le_add (u _) (v _)

theorem maximum (p : Q → Two.Instr Q) (k : Nat) (i : Q) (x y : Stack) :
    (plan p k i x y).length≤room x k * room y k := by
  induction k generalizing i x y with
  | zero =>
    rw [plan]
    exact Nat.mul_le_mul (positive x 0) (positive y 0)
  | succ k ih =>
    rw [plan]
    cases p i with
    | halt => exact Nat.mul_le_mul (positive x (k+1)) (positive y (k+1))
    | incX j =>
      exact Nat.le_trans (ih j x.more y) (Nat.mul_le_mul (larger x k) (larger y k))
    | incY j =>
      exact Nat.le_trans (ih j x y.more) (Nat.mul_le_mul (larger x k) (larger y k))
    | decX a b => exact frontier x y k _ _ (fun z => ih a z y) (fun z => ih b z y)
    | decY a b =>
      rw [Nat.mul_comm]
      exact frontier y x k _ _
        (fun z => by rw [Nat.mul_comm];exact ih a x z)
        (fun z => by rw [Nat.mul_comm];exact ih b x z)

theorem rectangles (p : Q → Two.Instr Q) (k : Nat) (i : Q) :
    (layout p k i).length≤(k+1)*(k+1) := maximum p k i origin origin

theorem packets (n m : Nat) (w : List Entry) : size (terms n m w)=37*w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [show size (terms n m (a::w))=37+size (terms n m w) by rfl,
      ih,List.length_cons]
    omega

def count (p : Q → Two.Instr Q) (k : Nat) (i : Q) := 37*(layout p k i).length
def nominal (p : Q → Two.Instr Q) (k : Nat) (i : Q) := 216*count p k i

theorem fixed (p : Q → Two.Instr Q) (s : Two.Config Q) (k : Nat) :
    size (data p s k)=count p k s.pc := packets _ _ _

theorem limit (p : Q → Two.Instr Q) (k : Nat) (i : Q) :
    count p k i≤37*((k+1)*(k+1)) := Nat.mul_le_mul_left _ (rectangles p k i)

theorem price (p : Q → Two.Instr Q) (s : Two.Config Q) (k : Nat) :
    cost (data p s k)=nominal p k s.pc := by rw [cost,fixed,nominal]

end Rule30.Collision.Tree.Ranges
