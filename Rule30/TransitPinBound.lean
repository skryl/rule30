import Rule30.TransitPinLayout

/-!
Any obstruction in the three-state test gives two explicit conflicting
program requests. The test is necessary at any common duration. Only
actual data outputs are tested. All padding bits may vary across programs,
but must be independent of the input data in each program.
-/
namespace Rule30.Controlled.Exact.Lift.Pins
open Arithmetic

variable {b p : Tape} {i m r n : Nat} {f g : Test}

/-- The difference chain for output i+2*r visits only marked sites. -/
def Marks (b : Tape) (i : Nat) : Nat → Prop
  | 0 => b i=true
  | r+1 => Marks b i r ∧ b (i+2*r+1)=true

theorem obstruction (z : openBit b n=false) :
    ∃ i r, i+2*(r+1)=n ∧ Marks b i (r+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => contradiction
    | 1 => contradiction
    | k+2 =>
      rw [openBit] at z
      cases c : b (k+1) with
      | false => simp [c] at z
      | true =>
        cases a : b k with
        | true => exact ⟨k,0,rfl,a,c⟩
        | false =>
          rw [c,if_pos rfl,a,if_neg (by decide)] at z
          obtain ⟨i,r,e,h⟩ := ih k (by omega) z
          refine ⟨i,r+1,by omega,h,?_⟩
          rwa [e]

def Padding (b p x : Tape) := ∀ j, b j=false → x j=p j

theorem Padding.flip {x : Tape} (a : Padding b p x) (v : b i=true) :
    Padding b p (Transit.Integrals.flip x i) := by
  intro j h
  have ne : j≠i := by rintro rfl;rw [v] at h;contradiction
  simpa [Transit.Integrals.flip,ne] using a j h

theorem along_marks (d : Marks b i r) (h : ∀ x, Padding b p x → f x=g x) :
    ∀ x, Padding b p x → chain i r f x=chain i r g x := by
  induction r generalizing f g with
  | zero =>
    intro x e
    rw [chain,chain,delta,delta,h _ e,h _ (e.flip d)]
  | succ r ih =>
    rw [chain,chain]
    exact ih d.1 (fun x e => by rw [delta,delta,h _ e,h _ (e.flip d.2)])

def product (i : Nat) : Nat → Test
  | 0 => bit i
  | r+1 => times (bit (i+2*r+1)) (product i r)

theorem reads_product (d : Marks b i r) : Reads b (i+2*r+1) (product i r) := by
  induction r with
  | zero => exact fun _ _ e => e i (by omega) d
  | succ r ih =>
    intro x y e
    rw [product,times,times,bit,bit,e _ (by omega) d.2,
      ih d.1 x y (fun _ lt v => e _ (by omega) v)]

theorem product_test (d : Marks b i r) :
    chain i r (product i r) = fun _ => true := by
  induction r with
  | zero =>
    funext x
    simp [chain,product,delta,bit,Transit.Integrals.flip]
  | succ r ih =>
    rw [chain,product,coefficient (reads_product d.1).small]
    exact ih d.1

/-- One common clock for all programs, with no restoration requirement. -/
def Weak (m : Nat) (b : Tape) :=
  ∃ t, ∀ a, Commands m b a →
    ∃ (w : Transit.Word) (p : Tape), w.length=t ∧
      ∀ x, Padding b p x → ∀ j, j<m → b j=true → scan w x j=(x j ^^ a j x)

theorem Weak.necessary (e : Weak m b) : Fits m b := by
  obtain ⟨t,library⟩ := e
  intro j lt z
  cases hj : b j with
  | false => rfl
  | true =>
    obtain ⟨i,r,eq,d⟩ := obstruction z
    subst j
    let a : Nat → Test := fun k => if k=i+2*(r+1) then product i (r+1) else fun _ => false
    have legal : Commands m b a := by
      intro k _ _
      unfold a
      split
      next h =>
        subst k
        intro x y h
        rw [product,times,times,bit,bit,h _ (by omega) d.2,
          reads_product d.1 x y (fun _ lt v => h _ (by omega) v)]
      exact fun _ _ _ => rfl
    obtain ⟨v,p,ev,hv⟩ := library (fun _ _ => false) (fun _ _ _ _ _ _ => rfl)
    obtain ⟨u,q,eu,hu⟩ := library a legal
    let j := i+2*(r+1)
    have base : chain i (r+1) (column id j) = fun _ => false := by
      funext x
      exact recorded m [] i (r+1) lt x
    have off : chain i (r+1) (column (scan v) j) p = false := by
      rw [along_marks d (p:=p) (g:=column id j) (fun x h => by
          unfold column;rw [hv x h _ lt hj];simp [j]) _ (fun _ _ => rfl),base]
    have onCell (x : Tape) (h : Padding b q x) :
        column (scan u) j x = plus (column id j) (product i (r+1)) x := by
      rw [column,hu x h _ lt hj,plus,column,id_eq]
      simp only [a,if_pos rfl]
      exact (show ∀ x d : Bool, (!(x ^^ d)) = (!x ^^ d) by decide) _ _
    have on : chain i (r+1) (column (scan u) j) q = true := by
      rw [along_marks d onCell _ (fun _ _ => rfl),chain_plus,base,product_test d];rfl
    unfold j at off on
    rw [recorded m u i (r+1) lt,eu] at on
    rw [recorded m v i (r+1) lt,ev,on] at off
    contradiction

theorem Weak.width (e : Weak m b) : 2*(report b m).count ≤ m+2 :=
  Nat.le_trans (Nat.le_add_right _ _) (room e.necessary)

end Rule30.Controlled.Exact.Lift.Pins
