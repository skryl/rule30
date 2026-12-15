import Rule30.DoubleTapeEndless

/-! Persistent writes on a finite but arbitrarily wide selection of
carry rays. An intervention at the highest selected bit adds half the
modulus, preserving both spatial counters. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape
open Ruler

variable {x z : Row} {o : Int} {a b : Nat} {r : Nat → Int}

def toggleCell (x : Row) (j : Int) : Row := fun k => x k ^^ decide (k=j)

theorem toggleCell.edge (x : Row) (j : Int) : Rightmost (toggleCell x j) x j := by
  constructor
  · simp [toggleCell]
  intro k hk
  simp [toggleCell,show k≠j by omega]

def edit (x : Row) (r : Nat → Int) (i n : Nat) :=
  toggleCell (run x (2020*i)) (r n+2020*i)

def editedDigits (x : Row) (r : Nat → Int) (i n t : Nat) : Arithmetic.Tape :=
  fun k => frame (edit x r i n) (2020*t) (r k+2020*i)

theorem decoded (v : Transit.Front.Rays z 2020 r)
    {n m : Nat} {w : Arithmetic.Tape} (e : Arithmetic.Agree n (digits z r m) w) :
    Transit.Front.find z 2020 r 0 0 w n=m%2^n := by
  apply v.unique (Nat.mod_lt m (Nat.two_pow_pos n))
  intro k hk
  have p := v.periodic 0 0 (m%2^n) n (m/2^n) k hk
  rw [Nat.mod_add_div] at p
  apply p.symm.trans
  simpa [Transit.Front.sample,digits] using e k hk

private theorem advance (x : Row) (i t : Nat) (j : Int) :
    frame (run x (2020*i)) (2020*t) (j+2020*i)=frame x (2020*(i+t)) j := by
  rw [frame,frame,←run_add,Nat.mul_add]
  congr 1
  omega

private theorem afterEdit (h : Incoming x o b)
    (q : Rightmost (shift z o) (stock 820) (-1)) (e : ∀ j<o, x j=z j)
    (v : Transit.Front.Rays z 2020 r) (lo : ∀ k, r k<o)
    (i n t : Nat) (le : i+t≤b) :
    Arithmetic.Agree (n+1) (digits z r (i+t+2^n)) (editedDigits x r i n t) := by
  intro k hk
  have y := Ruler.front (toggleCell.edge (run x (2020*i)) (r n+2020*i)) (2020*t)
  have f := h.sameLower q e (2020*(i+t)) (by omega) _ (lo k)
  rw [digits,Nat.mul_add _ (i+t),editedDigits,edit]
  by_cases eq : k=n
  · subst k
    rw [v.flip,←f,←advance]
    exact ((show ∀ a b : Bool, a≠b → a=(!b) by decide) _ _ y.1).symm
  have u := v.earlier (show k<n by omega)
  rw [(v.shift n (2020*(i+t))).2 _ u,←f,←advance]
  exact (y.2 _ (by omega)).symm

/-- A single physical change persists for every subsequent tick and
adds 2^n to the n+1 bit register through the incoming zero. -/
theorem Registers.addBit (h : Registers x o a b)
    (q : Rightmost (shift z o) (stock 820) (-1)) (e : ∀ j<o, x j=z j)
    (v : Transit.Front.Rays z 2020 r) (first : r 0=o-5)
    (i n : Nat) (le : i≤b) (room : leftCell (a+i)+1<r n+2020*i) :
    let y := edit x r i n
    Registers y (o+2020*i) (a+i) (b-i) ∧
    (∀ t, Rightmost (frame y t) (frame (run x (2020*i)) t) (r n+2020*i)) ∧
    ∀ t, i+t≤b →
      Transit.Front.find z 2020 r 0 0 (editedDigits x r i n t) (n+1) =
        (i+t+2^n)%2^(n+1) := by
  have h' := h.transfer i le
  have fi := v.upper n
  have lo (k : Nat) : r k<o := by have := v.upper k;omega
  refine ⟨⟨h'.left.copy ?_,h'.right.copy ?_,h'.apart⟩,
    Ruler.front (toggleCell.edge _ _),fun t lt => decoded v (afterEdit h.right q e v lo i n t lt)⟩
  · intro j hj
    simp [edit,toggleCell,show j≠r n+2020*i by omega]
  intro j hj
  simp [edit,toggleCell,show j≠r n+2020*i by omega]


/-- The zero-dependent write uses the very same ray as its data
input. A single earlier clearing of the B flag switches it from hold
to complement, with the saved bit unchanged at the intervention. -/
theorem Registers.readModifyWrite (h : Registers x o a b)
    {s : Bool} (u : Store x o false s) (pos : 0<b) :
    let y := clear x (o+1684)
    x (o-5)=s ∧ y (o-5)=s ∧ Registers y o a 0 ∧
    run x 1873 (o+1868)=s ∧ run y 1873 (o+1868)=(!s) := by
  obtain ⟨_,r,_⟩ := h.reset pos
  have v : Store (clear x (o+1684)) o false s := by
    unfold Store clear
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    exact u
  refine ⟨u.1,v.1,r,(u.read h.right).2.2.2.trans ?_,(v.read r.right).2.2.2.trans ?_⟩
  · simp [show b≠0 by omega]
  simp

end Rule30.Rotor.Front.Pair.Compass.DoubleTape
