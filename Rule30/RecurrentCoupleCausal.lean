import Rule30.RecurrentCoupleDense

/-!
On the linear-size seed a diagnostic copy can change either or both
current operands and independently invert their nonlinear output.
These three choices determine all later active pairs. Every old
loaded triple continues to report its original result.
-/
namespace Rule30.Recurrent.Couple

def probe (x : Row) (m : Nat) (e : Pair) (r : Bool) := drive (changeAt x m e) m r

variable {x : Row} {m : Nat}

theorem cause (a : Shield (localRow x m) (route m)) (e : Pair) (r : Bool) (k : Nat) :
    let g := law (both (record x m) e) ^^ r
    record (advanceMany (probe x m e r) (m+1) k) (m+1+k) = state (source g) k := by
  have h : Shield (localRow (changeAt x m e) m) (route m) := by
    rw [here]
    exact a.marked e
  have b := forward h r
  rw [record_change,if_pos rfl] at b
  rw [probe,(advances b.1 k).2,b.2]

theorem after_gate (a : Shield (localRow x m) (route m)) (k : Nat) :
    record (advanceMany (drive x m true) (m+1) k) (m+1+k) =
      both (record (advanceMany (wait x m) (m+1) k) (m+1+k)) (true,true) := by
  have u (b : Bool) := forward a b
  rw [← ordinary_drive x m,(advances (u true).1 k).2,(u true).2,
    (advances (u false).1 k).2,(u false).2,Bool.xor_false,coupled]

def atPass (p : Pair) (n : Nat) (d : Nat → Pair) (v : Nat → Bool) (i : Nat) :=
  advanceMany (aligned (dense p n d v) n) (2*n) i

theorem dense_cause (p : Pair) (n : Nat) (d : Nat → Pair) (v : Nat → Bool)
    (i : Nat) (e : Pair) (r : Bool) (k : Nat) :
    let y := atPass p n d v i
    let g := law (both (state p i) e) ^^ r
    record (advanceMany (probe y (2*n+i) e r) (2*n+i+1) k) (2*n+i+1+k) =
      state (source g) k := by
  have a := ready_dense p n d v
  have b := advances a.1 i
  have c := cause b.1 e r k
  rw [b.2,a.2.1] at c
  exact c

theorem same_right (x : Row) (m : Nat) (e : Pair) (r : Bool) (j : Int)
    (hi : location m+1 < j) :
    probe x m e r j = wait x m j := by
  have := slot_bounds (route m)
  rw [probe,no_change _ _ _ _ (by unfold early location at *;omega)]
  apply Ruler.same (a:=j) _ _ _ (Int.le_refl _)
  intro k lo
  exact off _ _ _ _ (by omega) (by omega)

theorem dense_immune (p : Pair) (n : Nat) (d : Nat → Pair) (v : Nat → Bool)
    (i : Nat) (e : Pair) (r : Bool) (t : Nat) (j : Int) (hi : 512 ≤ j) :
    let y := atPass p n d v i
    let z := probe y (2*n+i) e r
    Ruler.frame z t (j-displacement n) = Ruler.frame (wait y (2*n+i)) t (j-displacement n) := by
  have a : base sparse (2*n) ≤ base sparse (2*n+i) := by
    have := distance (Nat.le_add_right (2*n) i)
    change 19*(turns (2*n):Int) ≤ 19*(turns (2*n+i):Int)
    omega
  have := slot_bounds (route (2*n+i))
  dsimp only
  apply Ruler.same (a:=j-displacement n) _ _ _ (Int.le_refl _)
  intro k lo
  exact same_right _ _ _ _ _ (by unfold location displacement at *;omega)

end Rule30.Recurrent.Couple
