import Rule30.HiddenTileIvyBudEdit

/-! The same western tape supports infinitely many ordinary
turns, including after a single writer, child or memory edit. -/
namespace Rule30.HiddenTile.Ivy.Bud
open Willow (Slot encode)
open Routing.Op (LeftEq)
open Two.Feedback.Five (Held)
open Fir (view)

def build (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => program n (build n k)

def supply (n : Nat) : Row := fun j =>
  if j<0 then build n (-j).toNat j else false

def Aligned (x : Row) (n : Nat) (i : Slot) := Held x (supply n) (encode i)
def Running (x : Row) (n : Nat) (i : Slot) := Stage x i n (supply n)
def orbit (x : Row) (n k : Nat) := run x (length n*k)
def state (i : Slot) (k : Nat) := if k=0 then i else next i

variable {x y : Row} {i : Slot} {b : Bool} {n k u v : Nat} {j : Int}

theorem program.same (n : Nat) (l : j<0)
    (q : ∀a,j+1≤a → a<0 → x a=y a) : program n x j=program n y j := by
  apply Twig.makeSame id l
  intro a t p
  apply loaderSame _ p
  intro c h w
  apply stages.same _ w
  exact fun _ z s => q _ (by omega) s

theorem stable (n u v : Nat) (j : Int)
    (l : j<0) (a : -j≤↑u) (b : -j≤↑v) : build n u j=build n v j := by
  induction u generalizing v j with
  | zero => omega
  | succ u ih =>
    cases v with
    | zero => omega
    | succ v =>
      rw [build,build]
      apply program.same _ l
      intro k p q
      exact ih _ _ q (by omega) (by omega)

theorem installed (n : Nat) : LeftEq (supply n) (program n (supply n)) := by
  intro i hi
  rw [supply,if_pos hi,show (-i).toNat=((-i).toNat-1)+1 by omega,build]
  apply program.same _ hi
  intro k l q
  rw [supply,if_pos q]
  exact stable _ _ _ _ q (by omega) (by omega)

theorem length.pos (n : Nat) : 0<length n := by unfold length;omega

theorem Aligned.start (g : Aligned x n i) : Running x n i :=
  Stage.standard ⟨g.base.trans (installed _),g.data⟩

theorem initial (n : Nat) (i : Slot) :
    Aligned (Twig.fill (supply n) i) n i := Twig.initial supply n i

theorem product.recovered (v : Bool) : product (recovered v)=v := by cases v <;> decide

theorem next.fixed (i : Slot) : next (next i)=next i := by
  rw [next,next,product.recovered]

theorem state.succ (i : Slot) (k : Nat) : state i (k+1)=next (state i k) := by
  rw [state,state,if_neg (by omega)]
  split
  · rfl
  exact (next.fixed i).symm

theorem Running.atTurn (g : Running x n i) (k : Nat) :
    Running (orbit x n k) n (state i k) := by
  induction k with
  | zero => rw [orbit,Nat.mul_zero,run];exact g
  | succ k ih =>
    rw [orbit,Nat.mul_succ,run_add,state.succ]
    exact Aligned.start ih.turn

theorem Running.returned (g : Running x n i) (k : Nat) :
    Aligned (orbit x n (k+1)) n (next i) := by
  have h : Aligned (run (orbit x n k) (length n)) n (next (state i k)) :=
    (g.atTurn k).turn
  rw [←state.succ,state,if_neg (by omega),orbit,←run_add,←Nat.mul_succ] at h
  exact h

end Rule30.HiddenTile.Ivy.Bud
