import Rule30.HiddenFollowTallyProgram

/-!
A finite program loaded independently of the computed bit, its
accumulated balance and the future observation dates. The western
receiver may be chosen separately.
-/
namespace Rule30.HiddenFollow.Phase.Tally
open Loop.Refire (East)
open Ruler (frame)

def patch (x : Row) (j : Int) (p : Nat) : List Section → Row
  | [] => x
  | a::v => fun i =>
    let m := j-↑a.size
    if i<m then patch x m (p+a.advance) v i
    else if i<j then (a.word p).testBit (i-m).toNat else x i

def load (x : Row) (a b c : Bool) (u : List Job) :=
  patch (Bridge.source x a b c) (-1737) 3 (program u)

def ray (n : Nat) : Int := -6720-12354*↑n

variable {x y : Row} {j : Int} {p : Nat} {v : List Section}

theorem Placed.congr (h : Placed x j p v) (e : ∀ i<j, x i=y i) : Placed y j p v := by
  induction v generalizing j p with
  | nil => trivial
  | cons a v ih =>
    rw [Placed] at h ⊢
    refine ⟨fun k l => ?_,ih h.2 (fun i l => e i (by omega))⟩
    rw [←e _ (by omega)]
    exact h.1 k l

theorem installed (x : Row) (j : Int) (p : Nat) (v : List Section) :
    Placed (patch x j p v) j p v := by
  induction v generalizing j p with
  | nil => trivial
  | cons a v ih =>
    rw [Placed]
    constructor
    · intro k l
      simp only [patch,if_neg (show ¬j-↑a.size+↑k<j-↑a.size by omega),
        if_pos (show j-↑a.size+↑k<j by omega),
        show (j-↑a.size+↑k-(j-↑a.size)).toNat=k by omega]
    apply (ih _ _).congr
    intro i l
    simp only [patch,if_pos l]

theorem untouched (x : Row) (j : Int) (p : Nat) (v : List Section) (i : Int)
    (l : i<j-↑(width v) ∨ j≤i) : patch x j p v i=x i := by
  induction v generalizing j p with
  | nil => rfl
  | cons a v ih =>
    rw [width] at l
    rw [patch]
    dsimp only
    split
    · exact ih _ _ (by omega)
    split
    · omega
    rfl

theorem loaded (x : Row) (a b c : Bool) (u : List Job) :
    East (load x a b c u) (-1737) (Bridge.word a b c) ∧
      Placed (load x a b c u) (-1737) 3 (program u) := by
  refine ⟨fun i => ?_,installed _ _ _ _⟩
  rw [load,untouched _ _ _ _ _ (.inr (by omega)),Bridge.source,if_pos (by omega),
    show (-1737+↑i+1737:Int).toNat=i by omega]

theorem west (x : Row) (a b c : Bool) (u : List Job) (i : Int)
    (l : i<ray u.length) : load x a b c u i=x i := by
  have e := length u
  unfold ray at l
  rw [load,untouched _ _ _ _ _ (.inl (by omega)),Bridge.source,if_neg (by omega)]

set_option exponentiation.threshold 1800 in
theorem east (x : Row) (a b c : Bool) (u : List Job) (i : Int)
    (l : 44≤i) : load x a b c u i=false := by
  rw [load,untouched _ _ _ _ _ (.inr (by omega)),Bridge.source,if_pos (by omega)]
  have g := Nat.mod_eq_of_lt (Bridge.size a b c)
  rw [←g,Nat.testBit_mod_two_pow,decide_eq_false (by omega),Bool.false_and]

end Rule30.HiddenFollow.Phase.Tally
