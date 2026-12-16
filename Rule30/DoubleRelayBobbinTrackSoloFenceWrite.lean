import Rule30.DoubleRelayBobbinTrackSoloFenceBreak

/-! Writing a finite receiver trace uses only lower initial rays. Earlier ordinary and one-edit observations stay unchanged. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

namespace Fence

/-- Keep all depths strictly below d. -/
def Keep (x y : Row) (d : Nat) := ∀i>(11:Int)-↑d,x i=y i

variable {x y z : Row} {d m : Nat}

theorem Keep.small (a : Keep x y m) (l : d≤m) : Keep x y d :=
  fun i e => a i (by omega)

theorem Keep.join (a : Keep x y d) (b : Keep y z d) : Keep x z d :=
  fun i e => (a i e).trans (b i e)

theorem Keep.rev (a : Keep x y d) : Keep y x d := fun i h => (a i h).symm

theorem Keep.through (a : Keep x y (d+1)) : ∀i≥(11:Int)-↑d,x i=y i :=
  fun i e => a i (by omega)

theorem Keep.later (a : Keep x y d) (t : Nat) :
    Keep (Ruler.frame x t) (Ruler.frame y t) d :=
  fun i e => Ruler.same (a:=i) (fun j l => a j (by omega)) t i (Int.le_refl _)

theorem Keep.toggle (a : Keep x y d) (i : Int) : Keep (Queue.Flare.Copy.flip x i) (Queue.Flare.Copy.flip y i) d :=
  fun j l => by rw [Queue.Flare.Copy.flip,Queue.Flare.Copy.flip,a j l]

abbrev Read := Row → Column

structure Port (f : Read) : Prop where
  same : ∀{x y d}, Keep x y (d+1) → f x d=f y d
  diff : ∀{x y d}, Rightmost x y ((11:Int)-↑d) → f x d≠f y d

def view (A : Nat) (x : Row) (d : Nat) := Ruler.frame x (A+d) ((11:Int)-↑d)

def edited (A E K : Nat) (x : Row) :=
  view (A-E) (Queue.Flare.Copy.flip (Ruler.frame x E) ((11:Int)-↑K))

theorem direct (A : Nat) : Port (view A) :=
  ⟨fun {_ _ _} h => Ruler.same h.through _ _ (Int.le_refl _),
    fun {_ _ _} h => (Ruler.front h _).1⟩

theorem changed (A E K : Nat) : Port (edited A E K) := by
  refine ⟨fun {_ _ d} h => (direct _).same ((h.later E).toggle _),?_⟩
  intro x y d h
  apply (direct _).diff
  have a := Ruler.front h E
  refine ⟨?_,((show Keep _ _ d from a.2).toggle _ )⟩
  have b := a.1
  simp only [Queue.Flare.Copy.flip]
  split <;> simp_all

def put (f : Read) (d : Nat) (v : Bool) (x : Row) :=
  if f x d=v then x else Queue.Flare.Copy.flip x ((11:Int)-↑d)

theorem prior (f : Read) (d : Nat) (v : Bool) (x : Row) : Keep x (put f d v x) d := by
  intro i e
  unfold put
  split
  · rfl
  rw [Queue.Flare.Copy.flip,if_neg (by omega)]

variable {f : Read}

theorem written (a : Port f) (d : Nat) (v : Bool) (x : Row) :
    f (put f d v x) d=v := by
  by_cases e : f x d=v
  · rwa [put,if_pos e]
  have z : Rightmost x (put f d v x) ((11:Int)-↑d) :=
    ⟨by simp [put,e,Queue.Flare.Copy.flip],prior f d v x⟩
  exact (Bool.eq_not_of_ne (a.diff z).symm).trans (Bool.eq_not_of_ne (Ne.symm e)).symm

def fill (f : Read) (m : Nat) (v : Column) (x : Row) : Nat → Row
  | 0 => x
  | n+1 => put f (m+n) (v (m+n)) (fill f m v x n)

theorem filled (a : Port f) (m : Nat) (v : Column) (x : Row) (n : Nat) :
    Keep x (fill f m v x n) m ∧ ∀d,m≤d → d<m+n → f (fill f m v x n) d=v d := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl,fun _ _ l => by omega⟩
  | succ n ih =>
    rw [fill]
    have k := prior f (m+n) (v (m+n)) (fill f m v x n)
    refine ⟨ih.1.join (k.small (by omega)),fun d l h => ?_⟩
    by_cases eq : d=m+n
    · rw [eq,written a]
    exact (a.same (k.rev.small (by omega))).trans (ih.2 _ l (by omega))

end Fence

end Rule30.DoubleRelay.Bobbin.Track.Solo
