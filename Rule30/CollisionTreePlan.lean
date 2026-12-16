import Rule30.CollisionTreeRanges

/-! A table-dependent symbolic partition. The Plan has no
argument for either counter. Input data enters only at the
literal packet positions in its final fixed list of terms. -/
namespace Rule30.Collision.Tree.Ranges
open Polynomial Cutoff
variable {Q : Type}

def plan (p : Q → Two.Instr Q) : Nat → Q → Stack → Stack → List Entry
  | 0,i,x,y => [⟨x,y,live (p i)⟩]
  | k+1,i,x,y =>
    match p i with
    | .halt => [⟨x,y,false⟩]
    | .incX j => plan p k j x.more y
    | .incY j => plan p k j x y.more
    | .decX a b => debit x (fun z => plan p k a z y) (fun z => plan p k b z y)
    | .decY a b => debit y (plan p k a x) (plan p k b x)

def result (p : Q → Two.Instr Q) (k : Nat) (i : Q) (n m : Nat) :=
  running p ⟨i,n,m⟩ k

theorem decX (p : Q → Two.Instr Q) (k : Nat) (i a b : Q)
    (h : p i=.decX a b) (n m : Nat) :
    result p (k+1) i n m=
      choose n (fun j => result p k a j m) (fun j => result p k b j m) := by
  rw [result,next,Two.step,h,choose]
  dsimp only
  split <;> rfl

theorem decY (p : Q → Two.Instr Q) (k : Nat) (i a b : Q)
    (h : p i=.decY a b) (n m : Nat) :
    result p (k+1) i n m=choose m (result p k a n) (result p k b n) := by
  rw [result,next,Two.step,h,choose]
  dsimp only
  split <;> rfl

theorem amount_more (x : Stack) (n : Nat) : amount x.more n=amount x n+1 := by
  unfold amount Stack.more
  dsimp only
  omega

theorem evaluated (p : Q → Two.Instr Q) (k : Nat) (i : Q) (x y : Stack) (n m : Nat) :
    total n m (plan p k i x y)=
      credit x n (contains y m) (result p k i (amount x n) (amount y m)) := by
  induction k generalizing i x y with
  | zero => exact one _ _ _ _ _
  | succ k ih =>
    rw [plan]
    cases h : p i with
    | halt =>
      have q : Two.stopped p ⟨i,amount x n,amount y m⟩ := h
      rw [one,result,running,Two.fixed q]
      dsimp only
      rw [h];rfl
    | incX j =>
      rw [ih,amount_more,result,result,next,Two.step,h]
      rfl
    | incY j =>
      rw [ih,amount_more,result,result,next,Two.step,h]
      rfl
    | decX a b =>
      rw [decX p k i a b h]
      exact debit_value x _ _ n m n (contains y m)
        (fun z => result p k a z (amount y m))
        (fun z => result p k b z (amount y m))
        (fun z => ih a z y) (fun z => ih b z y)
    | decY a b =>
      rw [decY p k i a b h,flip x y n m]
      exact debit_value y _ _ n m m (contains x n)
        (result p k a (amount x n)) (result p k b (amount x n))
        (fun z => (ih a x z).trans (flip x z n m _))
        (fun z => (ih b x z).trans (flip x z n m _))

def layout (p : Q → Two.Instr Q) (k : Nat) (i : Q) := plan p k i origin origin
def data (p : Q → Two.Instr Q) (s : Two.Config Q) (k : Nat) :=
  terms s.x s.y (layout p k s.pc)
def row (p : Q → Two.Instr Q) (s : Two.Config Q) (k : Nat) := install (data p s k)

theorem score (p : Q → Two.Instr Q) (s : Two.Config Q) (k : Nat) :
    value (data p s k)=↑(running p s k).toNat := by
  have e := evaluated p k s.pc origin origin s.x s.y
  have z (n : Nat) : amount origin n=n := by simp [amount,origin]
  have t (n : Nat) : contains origin n=true := by simp [contains,upper,lower,origin]
  rw [credit,z,z,t,t,result] at e
  change value (data p s k)=_ at e
  rw [e]
  cases running p s k <;> rfl

end Rule30.Collision.Tree.Ranges
