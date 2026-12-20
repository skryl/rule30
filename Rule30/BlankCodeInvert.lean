import Rule30.BlankCodeLayout

/-!
The two known zeros before a cell permit unique backward
integration of the preceding interval. When the output interval
is blank this propagates a fresh pair of zeros.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

def PairOff (x : Row) (c : Int) := x (c-1)=false ∧ x c=false

def Block (m : Nat) (x : Row) (b c : Int) (a : Bool) :=
  ∀i : Int, 0≤i → i<↑m → x (c+i)=(a && x (b+i))

theorem Block.prev {a : Bool} (q : Block m (step x) b c a)
    (u : PairOff x (b+↑m)) (v : PairOff x (c+↑m)) :
    ∀i : Int, 0≤i → i≤↑m+1 → x (c+i-1)=(a && x (b+i-1)) := by
  let matchAt := fun i : Int => x (c+i-1)=(a && x (b+i-1))
  have go (k : Nat) (bound : k≤m) :
      matchAt (↑m-k) ∧ matchAt (↑m-k+1) := by
    induction k with
    | zero =>
      simp only [matchAt,Int.natCast_zero,Int.sub_zero,←Int.add_assoc,Int.add_sub_cancel]
      exact ⟨by rw [u.1,v.1,Bool.and_false],by rw [u.2,v.2,Bool.and_false]⟩
    | succ k ih =>
      let j := (m:Int)-↑k
      obtain ⟨r,s⟩ := ih (by omega)
      rw [show (m:Int)-↑(k+1)=j-1 by unfold j;omega,Int.sub_add_cancel]
      refine ⟨?_,r⟩
      have g := q (j-1) (by unfold j;omega) (by unfold j;omega)
      change x (c+j-1)=(a && x (b+j-1)) at r
      change x (c+(j+1)-1)=(a && x (b+(j+1)-1)) at s
      rw [←Int.add_assoc,←Int.add_assoc,Int.add_sub_cancel,Int.add_sub_cancel] at s
      rw [step,step,localRule,localRule,show c+(j-1)=c+j-1 by omega,show b+(j-1)=b+j-1 by omega,
        Int.sub_add_cancel,Int.sub_add_cancel,r,s] at g
      unfold matchAt
      rw [show c+(j-1)=c+j-1 by omega,show b+(j-1)=b+j-1 by omega]
      cases a
      · simpa using g
      simpa using g
  intro i l r
  by_cases d : i≤↑m
  · have e := (go (↑m-i).toNat (by omega)).1
    rwa [show (m:Int)-↑(↑m-i).toNat=i by omega] at e
  have e := (go 0 (by omega)).2
  rwa [show (m:Int)-↑(0:Nat)+1=i by omega] at e

theorem Block.off (q : Block m (step x) b c false) (v : PairOff x (c+↑m)) :
    PairOff x c := by
  have h : Block m (step x) c c false := by
    intro i l r
    rw [q i l r,Bool.false_and,Bool.false_and]
  have a := h.prev v v 0 (by omega) (by omega)
  have d := h.prev v v 1 (by omega) (by omega)
  simpa [PairOff] using And.intro a d

theorem Block.lift {a : Bool} (q : Block m (step x) b c a)
    (u : PairOff x (b+↑m)) (v : PairOff x (c+↑m)) :
    Block m x (b+1) (c+1) a := by
  intro i l r
  have f := q.prev u v (i+2) (by omega) (by omega)
  rwa [show c+(i+2)-1=c+1+i by omega,show b+(i+2)-1=b+1+i by omega] at f

end Rule30.BlankCode
