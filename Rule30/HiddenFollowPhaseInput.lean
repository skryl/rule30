import Rule30.HiddenFollowPhaseProduct

/-!
A concrete finite installation. Each successive instruction goes
immediately west of its predecessor. Its clock phase depends only
on its instruction index. Arbitrary cells outside the occupied
interval can supply a receiver or the background.
-/
namespace Rule30.HiddenFollow.Phase
open HiddenTile

def place (x : Row) (j : Int) (p : Nat) : List Bool → Row
  | [] => x
  | b::v => fun i =>
    let m := j-↑(span b)
    if i<m then place x m (p+13) v i
    else if i<j then (body b p).testBit (i-m).toNat else x i

def cap (x : Row) (j : Int) : Row := fun i =>
  if j≤i ∧ i<j+20 then State.low.code.testBit (i-j).toNat else x i

def load (x : Row) (j : Int) (u : List (Bool × Bool)) : Row :=
  place (cap x j) j 18 (compile u)

variable {x y : Row} {j : Int} {p : Nat} {v : List Bool}

theorem Cold.congr (h : Cold x j p v) (e : ∀ i<j, x i=y i) : Cold y j p v := by
  induction v generalizing j p with
  | nil => trivial
  | cons b v ih =>
    rw [Cold] at h ⊢
    refine ⟨fun k l => ?_,ih h.2 (fun i l => e i (by omega))⟩
    rw [←e _ (by omega)]
    exact h.1 k l

theorem cold (x : Row) (j : Int) (p : Nat) (v : List Bool) : Cold (place x j p v) j p v := by
  induction v generalizing j p with
  | nil => trivial
  | cons b v ih =>
    rw [Cold]
    constructor
    · intro k l
      simp only [place,if_neg (show ¬j-↑(span b)+↑k<j-↑(span b) by omega),
        if_pos (show j-↑(span b)+↑k<j by omega),
        show (j-↑(span b)+↑k-(j-↑(span b))).toNat=k by omega]
    apply (ih _ _).congr
    intro i l
    simp only [place,if_pos l]

theorem untouched (x : Row) (j : Int) (p : Nat) (v : List Bool) (i : Int)
    (l : i<j-↑(distance v) ∨ j≤i) : place x j p v i=x i := by
  induction v generalizing j p with
  | nil => rfl
  | cons b v ih =>
    rw [distance] at l
    rw [place]
    dsimp only
    split
    · exact ih _ _ (by omega)
    split
    · omega
    rfl

theorem loaded (x : Row) (j : Int) (u : List (Bool × Bool)) : Installed (load x j u) j u := by
  refine ⟨fun i l => ?_,cold _ _ _ _⟩
  change i<20 at l
  rw [load,untouched _ _ _ _ _ (.inr (by omega)),cap,if_pos (by omega),
    show (j+↑i-j).toNat=i by omega]

theorem west (x : Row) (j : Int) (u : List (Bool × Bool)) (i : Int)
    (l : i<j-5736*↑u.length) : load x j u i=x i := by
  have e := (total u).1
  rw [load,untouched _ _ _ _ _ (.inl (by omega)),cap,if_neg (by omega)]

theorem east (x : Row) (j : Int) (u : List (Bool × Bool)) (i : Int)
    (l : j+20≤i) : load x j u i=x i := by
  rw [load,untouched _ _ _ _ _ (.inr (by omega)),cap,if_neg (by omega)]

end Rule30.HiddenFollow.Phase
