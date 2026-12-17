import Rule30.GridProductCoverage

/-!
One control bit separates the two possible fresh addresses at the
next handoff. Changing the second digit in any input block reverses
that control. Changing the third digit reverses the next data result
without changing its address. Both are unedited-orbit comparisons.
-/
namespace Rule30.Grid.Product
open Wire (Digits)
open Wire.Peres (Data)
open Wire.Head (differs flip)

def address (m : Nat) (p : Data) (w : Digits) (j : Nat) :=
  offset (rowAt m p w j)

theorem choice_change {x y : Row} (h : Rightmost x y 2) : offset y=1-offset x := by
  rw [offset,offset,←h.2 3 (by decide),←h.2 4 (by decide)]
  exact (show ∀ a b v : Bool,a≠b → select b v=1-select a v by decide) _ _ _ h.1

theorem physical (x : Row) :
    offset (run (DelayWord.replace x (-1) (!x (-1))) 3)=1-offset (run x 3) := by
  have h : Rightmost x (DelayWord.replace x (-1) (!x (-1))) (-1) := by
    constructor
    · simp [DelayWord.replace]
    intro j l
    rw [DelayWord.replace,if_neg (by omega)]
  exact choice_change (h.after 3)

theorem advance (m : Nat) (p : Data) (w : Digits) (j : Nat) :
    rowAt m p w (j+1)=run (rowAt m p w j) 3 := by
  unfold rowAt view
  rw [Nat.mul_succ,←Nat.add_assoc,run_add _ _ 3]

theorem steer (m : Nat) (p : Data) {w v : Digits} {j : Nat} (h : differs w v (3*j+1)) :
    (∀ k≤j,address m p w k=address m p v k) ∧
      address m p v (j+1)=1-address m p w (j+1) := by
  constructor
  · intro k l
    have f : Same w v (3*k+0) := fun i u => h.2 _ (by omega)
    have d := above m p (j:=k) (k:=0) f
    rw [address,address,offset,offset,d _ (by decide),d _ (by decide),d _ (by decide)]
  rw [address,address,advance,advance]
  exact choice_change ((enters m p (t:=3*j) (k:=1) h).after 3)

theorem separate (m : Nat) (p : Data) {w v : Digits} {j : Nat}
    (h : differs w v (3*j+2)) :
    address m p w (j+1)=address m p v (j+1) ∧
      state m p w (j+1)≠state m p v (j+1) := by
  have f : Rightmost (rowAt m p w (j+1)) (rowAt m p v (j+1)) 1 := by
    rw [advance,advance]
    exact (enters m p (t:=3*j) (k:=2) h).after 3
  refine ⟨?_,f.1⟩
  rw [address,address,offset,offset,f.2 _ (by decide),f.2 _ (by decide),f.2 _ (by decide)]

/-- The four raw choices of the last two digits give both possible
addresses, each with both possible output bits. No other initial
cells change. -/
theorem independent (m : Nat) (p : Data) (w : Digits) (j : Nat) :
    let y := flip w (3*j+1)
    let z := flip w (3*j+2)
    let r := flip y (3*j+2)
    let next := fun v => address m p v (j+1)
    let data := fun v => state m p v (j+1)
    next y=1-next w ∧ next w=next z ∧ next y=next r ∧
      data w≠data z ∧ data y≠data r := by
  have a := (steer m p (j:=j) (Wire.Head.flipped w _)).2
  have b := separate m p (j:=j) (Wire.Head.flipped w _)
  have c := separate m p (j:=j) (Wire.Head.flipped (flip w (3*j+1)) _)
  exact ⟨a,b.1,c.1,b.2,c.2⟩

/-- The data-dependent address identifies which following literal
can itself turn the use of this generated output on or off. -/
theorem reuse (m : Nat) (p : Data) (w : Digits) (j : Nat) :
    let k := j+1
    let v := flip w (3*k+address m p w k)
    state m p w k=state m p v k ∧ address m p w k=address m p v k ∧
      (instruction m p v k).keep= !(instruction m p w k).keep := by
  let k := j+1
  have f := paired m p w k
  refine ⟨f.1 1 (by decide),f.2.1,?_⟩
  dsimp only
  rw [instruction,instruction,uses,uses]
  exact f.2.2.1

end Rule30.Grid.Product
