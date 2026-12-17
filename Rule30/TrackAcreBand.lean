import Rule30.TrackAcreLayout

/-! At the beginning of the common preparation window each data
position has the same east flank for every input of this length.
The proof uses only the first 55 cells of each separated band. -/
namespace Rule30.TrackAcre
open HiddenTile.Ivy.Fifo (Word)
open Watched.Control.Seven.Edge.Sound.RelayGate
open Rule30.Two.Feedback.Five
open Dwell (profile)
set_option Elab.async false
set_option maxRecDepth 2500

def origin (i : Nat) : Int := -57*↑(5*index i:Nat)-1
def site (n i : Nat) : Int := Fold.address n 0-285*↑(index i)

theorem idle (k : Nat) : Fold.stream (zero k)=zero (5*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show zero (k+1)=false::zero k from rfl,
      show Fold.stream (false::zero k)=Fold.block false ++ Fold.stream (zero k) from rfl,
      ih,Nat.mul_succ,Nat.add_comm (5*k),zeros]
    rfl

private theorem compare (u : Word) (y : Row) (i k : Nat)
    (l : u.length=5*start i) (r : k<55) :
    load u (load (zero (5*wait i)) y) (origin i+k)=
      load (zero (5*index i)) y (origin i+k) := by
  have p := pause i
  rcases margin i with e|m
  · have w : u=[] := List.length_eq_zero_iff.mp (by omega)
    rw [w,show wait i=index i by omega];rfl
  let g := 5*wait i-1
  have q : 5*wait i=g+1 := by unfold g;omega
  have a : u.length=(zero u.length).length := by simp [zero]
  have b : 939+711*u.length≤57*(u.length+g) := by unfold g;omega
  have v : origin i+k < -57*↑(u.length+g:Nat) := by unfold origin g;omega
  have t := Dwell.separate a b (slot false y) _ v
  rw [q,zeros,Dwell.append,
    show 5*index i=u.length+(g+1) by omega,zeros u.length,zeros g,
    Dwell.append,Dwell.append]
  exact t

private theorem isolated (a : Bool) (y : Row) (i k : Nat) (l : k<55) :
    load (zero (5*index i)) (slot a y) (origin i+k)=
      (profile (origin i+k) ^^ (decide (k=0) && a)) := by
  let m := 5*index i
  have e : (zero m).length=m := List.length_replicate
  have r := gap i
  have p : origin i+k<0 := by unfold origin;omega
  have h : load (zero m) (slot false profile) (origin i+k)=profile (origin i+k) := by
    have t := Dwell.hold (m+1) _ p
    change load (zero (m+1)) profile (origin i+k)=profile (origin i+k) at t
    rw [zeros,Dwell.append] at t
    exact t
  by_cases d : k=0
  · subst k
    have t := Dwell.address (zero m) (slot a y) (slot false profile)
    dsimp only at t
    rw [e] at t
    have f := (wire (x:=slot a y) (b:=a) (y:=y) (fun _ _ => rfl)).1
    have g := (wire (x:=slot false profile) (b:=false) (y:=profile) (fun _ _ => rfl)).1
    rw [f,g,Bool.xor_false] at t
    simp only [Int.natCast_zero,Int.add_zero,decide_true,Bool.true_and] at h ⊢
    have v (b c : Bool) : (b ^^ c)=a → b=(c ^^ a) := by cases b <;> cases c <;> cases a <;> decide
    apply v
    rw [←h]
    exact t
  have s := Dwell.fixed (zero m) (slot a y) (slot false profile) (origin i+k)
    (by rw [e];unfold origin m;omega) p
  rw [decide_eq_false d,Bool.false_and,Bool.xor_false]
  exact s.trans h

theorem band {x y : Row} {s : State} {u v : Word} {a : Bool} {i : Nat}
    (h : Live x (Fold.stream (u++zero (wait i)++a::v) ++ [true]) y s)
    (l : u.length=start i) (k : Nat) (r : k<55) :
    x (origin i+k)=(profile (origin i+k) ^^ (decide (k=0) && a)) := by
  have m : Fold.stream (u++zero (wait i)++a::v) ++ [true]=Fold.stream u ++
      (zero (5*wait i) ++ a::false::false::false::false::(Fold.stream v ++ [true])) := by
    rw [←idle]
    simp [Fold.stream,Fold.block,List.flatMap_append]
  have p := h.base
  rw [m,Dwell.append,Dwell.append,load] at p
  have d := gap i
  rw [p _ (by unfold origin;omega),compare _ _ i k (by rw [Fold.width,l]) r,isolated _ _ _ _ r]

end Rule30.TrackAcre
