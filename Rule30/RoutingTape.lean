import Rule30.Routing

/-!
Infinite versions of the triangular control tape operations. Each
command sets the next left half-line independently of the data and
unused right cells. Agreement on a finite suffix is both necessary
and sufficient for agreement on the corresponding next suffix.
-/
namespace Rule30.Routing.Op

/-- The part of the tape strictly left of the data. -/
def LeftEq (x y : Row) : Prop := ∀ i, i < 0 → x i = y i

variable {o : Op} {x y z : Row} {n : Nat}

theorem LeftEq.trans (h : LeftEq x y) (k : LeftEq y z) : LeftEq x z :=
  fun i hi => (h i hi).trans (k i hi)

theorem LeftEq.symm (h : LeftEq x y) : LeftEq y x := fun i hi => (h i hi).symm

theorem LeftEq.pins (h : LeftEq x y) (n : Nat) : Pins x n y := fun i _ hi => h i hi

theorem Present.other (h : o.Present x) (e : LeftEq y x) : o.Present y := by
  intro i hi
  rw [e _ (by omega)]
  exact h i hi

private theorem keep (o : Op) (y : Row) (n k : Nat) {i : Int} (hi : -o.width-n ≤ i) :
    o.fill y (n+k) i = o.fill y n i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ,fill]
    exact (if_neg (show i ≠ -(↑(n+k):Int)-1-o.width by omega)).trans ih

/-- The unique initial left tape producing a given next tape under a command. -/
def load (o : Op) (y : Row) : Row := fun i => o.fill y (-i).toNat i

theorem ready (safe : o.Safe) (y : Row) :
    o.Present (o.load y) ∧ LeftEq (o.turn (o.load y)) y := by
  have forN (n : Nat) : o.Present (o.load y) ∧ Pins (o.turn (o.load y)) n y := by
    apply advance safe
    intro i hi _
    unfold load
    have low : -(o.width:Int)-n ≤ i := by omega
    rcases Nat.le_total n (-i).toNat with h|h
    · rw [show (-i).toNat = n+((-i).toNat-n) by omega]
      exact keep o y n _ low
    · symm
      rw [show n = (-i).toNat+(n-(-i).toNat) by omega]
      exact keep o y _ _ (by omega)
  exact ⟨(forN 0).1, fun i hi => (forN (-i).toNat).2 i (by omega) hi⟩

theorem readied (safe : o.Safe) (e : LeftEq x (o.load y)) :
    o.Present x ∧ LeftEq (o.turn x) y := by
  have r := ready safe y
  have p := r.1.other e
  exact ⟨p, LeftEq.trans (shield safe p e) r.2⟩

/-- A command is uniquely invertible just to the left of its own word.
The conclusion needs no agreement of the operands on the right. -/
theorem recover (safe : o.Safe) (hx : o.Present x) (hy : o.Present y)
    (after : Pins (o.turn x) n (o.turn y)) : Pins x (o.width+n) y := by
  let z : Row := fun i => if i < 0 then x i else y i
  have pre : LeftEq x z := fun i h => (if_pos h).symm
  have same := shield safe hx pre
  have near : ∀ k : Nat, k ≤ n → ∀ i : Int, -o.width-k ≤ i → z i = y i := by
    intro k
    induction k with
    | zero =>
      intro _ i hi
      unfold z
      split
      · have small : (i+o.width).toNat < o.width := by omega
        have eq := (hx _ small).symm.trans (hy _ small)
        rwa [show -(o.width:Int)+↑(i+o.width).toNat = i by omega] at eq
      · rfl
    | succ k ih =>
      intro hk i hi
      by_cases h : -o.width-k ≤ i
      · exact ih (by omega) i h
      let j : Int := -k-1
      have eq : o.turn z j = o.turn y j :=
        (same _ (by unfold j; omega)).symm.trans
          (after j (by unfold j; omega) (by unfold j; omega))
      have a := edge z y o.ticks (j+o.ticks-o.width)
        (fun r hr => ih (by omega) r (by unfold j at hr; omega))
      rw [show j+o.ticks-o.width-o.ticks = i by unfold j; omega] at a
      change (o.turn z j ^^ o.turn y j) = _ at a
      rw [eq] at a
      have cancel (a b c : Bool) : (a ^^ a) = (b ^^ c) → b = c := by decide +revert
      exact cancel _ _ _ a
  intro i hi lo
  exact (pre i lo).trans (near n (by omega) i (by omega))

theorem preserve (safe : o.Safe) (p : Pins x n y) :
    Pins (o.load x) (o.width+n) (o.load y) := by
  have a := ready safe x
  have b := ready safe y
  apply recover safe a.1 b.1
  intro i hi lo
  rw [a.2 i lo,b.2 i lo]
  exact p _ hi lo

end Rule30.Routing.Op
