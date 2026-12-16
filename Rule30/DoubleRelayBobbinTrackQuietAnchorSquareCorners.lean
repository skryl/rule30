import Rule30.DoubleRelayBobbinTrackQuietAnchorSquareObstruction

/-! Orient the exceptional corner of a nonlinear square.
A half-period translation exchanges a unique high for a unique low. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Square
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Axis
set_option Elab.async false


def corner (a b x y : Bool) := (x ^^ a) || (y ^^ b)

def score (u v w z a b : Bool) := decide
  (u=corner a b false false ∧ v=corner a b true false ∧
   w=corner a b false true ∧ z=corner a b true true)

def vector (j k : Nat) (u : Word) (x y : Bool) := put x (j+1) (put y k u)

def matchAt (f : Paint) (j k : Nat) (a b : Bool) : Paint :=
  fun u => score (f (vector j k u false false)) (f (vector j k u true false))
    (f (vector j k u false true)) (f (vector j k u true true)) a b

def labels (n : Nat) (f : Paint) (j k : Nat) (a b : Bool) :=
  (words n).filter (matchAt f j k a b)

theorem four {n j k : Nat} {f : Paint} {a b : Bool} {u : Word}
    (h : u∈labels n f j k a b) :
    u.length=n ∧ ∀x y,f (vector j k u x y)=corner a b x y := by
  obtain ⟨l,e⟩ := List.mem_filter.mp h
  rw [matchAt,score,decide_eq_true_eq] at e
  refine ⟨(mem n _).mp l,?_⟩
  intro x y
  cases x <;> cases y
  · exact e.1
  · exact e.2.2.1
  · exact e.2.1
  exact e.2.2.2

private theorem count (u v w z : Bool) :
    ((u ^^ v) ^^ (w ^^ z)).toNat=
      (score u v w z false false).toNat+(score u v w z false true).toNat+
      (score u v w z true false).toNat+(score u v w z true true).toNat+
      (score (!u) (!v) (!w) (!z) false false).toNat+(score (!u) (!v) (!w) (!z) false true).toNat+
      (score (!u) (!v) (!w) (!z) true false).toNat+(score (!u) (!v) (!w) (!z) true true).toNat := by
  decide +revert

private theorem head (u : Word) (w : List Word) (f : Paint) :
    ((u::w).filter f).length=(f u).toNat+(w.filter f).length := by
  rw [List.filter_cons]
  cases f u <;> simp [Bool.toNat,Nat.add_comm]

variable {f : Nat → Paint} {p : Nat} (a : Anti f p) (i j k : Nat)
include a

private theorem tally (w : List Word) :
    let cnt := fun m x y => (w.filter (matchAt (f m) j k x y)).length
    (w.filter (cross (axis (slope (f i) j) k false) (axis (slope (f i) j) k true))).length=
      cnt i false false+cnt i false true+cnt i true false+cnt i true true+
      cnt (i+p) false false+cnt (i+p) false true+cnt (i+p) true false+cnt (i+p) true true := by
  induction w with
  | nil => rfl
  | cons u w ih =>
    dsimp only at ih ⊢
    simp only [head]
    have e :
        (cross (axis (slope (f i) j) k false) (axis (slope (f i) j) k true) u).toNat=
          (matchAt (f i) j k false false u).toNat+(matchAt (f i) j k false true u).toNat+
          (matchAt (f i) j k true false u).toNat+(matchAt (f i) j k true true u).toNat+
          (matchAt (f (i+p)) j k false false u).toNat+(matchAt (f (i+p)) j k false true u).toNat+
          (matchAt (f (i+p)) j k true false u).toNat+(matchAt (f (i+p)) j k true true u).toNat := by
      unfold Anti at a
      simp only [matchAt,a]
      exact count _ _ _ _
    omega

theorem popular (n : Nat) :
    ∃r≤i+p,∃x y,edges (n+1) (slope (f i) j) k≤8*(labels n (f r) j k x y).length := by
  let v := edges (n+1) (slope (f i) j) k
  by_cases h : ∃r≤i+p,∃x y,v≤8*(labels n (f r) j k x y).length
  · exact h
  have e (r : Nat) (l : r≤i+p) (x y : Bool) :
      8*(labels n (f r) j k x y).length<v :=
    Nat.lt_of_not_ge (fun t => h ⟨r,l,x,y,t⟩)
  have s := tally a i j k (words n)
  have e₀ := e i (by omega) false false
  have e₁ := e i (by omega) false true
  have e₂ := e i (by omega) true false
  have e₃ := e i (by omega) true true
  have e₄ := e (i+p) (by omega) false false
  have e₅ := e (i+p) (by omega) false true
  have e₆ := e (i+p) (by omega) true false
  have e₇ := e (i+p) (by omega) true true
  simp only [labels,v,edges,mass,Nat.add_sub_cancel] at *
  omega

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Square
