import Rule30.Quad.HiddenControl

/-!
Distinct phase encodings, a dependence witness for every control
digit, and realization from the finite preparation of the hidden bank.
-/
namespace Rule30.Quad.Hidden.Control
open HeadContact (Train)
open Ruler (frame add)

private theorem append (f : Nat → Bool) (s a b : Nat) :
    parity f s (a+b)=(parity f s a ^^ parity f (s+a) b) := by
  induction b with
  | zero => simp [parity]
  | succ b ih =>
    rw [←Nat.add_assoc,parity,ih,parity,←Nat.add_assoc]
    exact (show ∀ u v w : Bool, (u ^^ v ^^ w)=(u ^^ (v ^^ w)) by decide) _ _ _

private theorem twins (f : Nat → Bool) (s n : Nat)
    (h : ∀ y<n, f (s+y)=f (s+y+n)) : parity f s (n+n)=false := by
  have equal (j : Nat) (hj : j≤n) : parity f s j=parity f (s+n) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [parity,parity,ih (by omega),h j (by omega),show s+j+n=s+n+j by omega]
  rw [append,equal n (Nat.le_refl _)]
  simp

private theorem pairs (f : Nat → Bool) (m n : Nat)
    (h : ∀ z<m, ∀ y<n, f ((n+n)*z+y)=f ((n+n)*z+y+n)) :
    parity f 0 ((n+n)*m)=false := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ,append,ih (fun i hi => h i (by omega)),Nat.zero_add,
      twins f _ n (h m (by omega))]
    rfl

/-- Two phase indices in the first cycle differ in digit r alone
and make opposite decisions at the physical target. -/
theorem sensitive (e : Train) (i k r : Nat) (lt : r<k) :
    ∃ z<2^(k-(r+1)), ∃ y<2^r,
      select e i k (2^(r+1)*z+y) ≠ select e i k (2^(r+1)*z+y+2^r) := by
  apply Classical.byContradiction
  intro missing
  have h : ∀ z<2^(k-(r+1)), ∀ y<2^r,
      select e i k ((2^r+2^r)*z+y)=select e i k ((2^r+2^r)*z+y+2^r) := by
    intro z zh y yh
    apply Classical.byContradiction
    intro a
    apply missing
    refine ⟨z,zh,y,yh,?_⟩
    rwa [Nat.pow_succ,Nat.mul_two]
  have bad := pairs _ _ _ h
  rw [←Nat.mul_two,←Nat.pow_succ,←Nat.pow_add,Nat.add_sub_of_le (by omega),odd] at bad
  contradiction

private theorem flipOdd (e : Train) (s r z : Nat) :
    e.phase (s+2^r*(2*z+1)) (e.ray r)=(!e.phase s (e.ray r)) := by
  induction z with
  | zero => simpa using e.carry s r
  | succ z ih =>
    rw [show 2*(z+1)+1=2*z+1+1+1 by omega,Nat.mul_succ,Nat.mul_succ,
      ←Nat.add_assoc,←Nat.add_assoc,e.carry,e.carry,ih]
    simp

/-- The control is stored strictly above the target. The two phases
are distinguished by a literal cell on an earlier tap. -/
theorem different (e : Train) (i k s t : Nat) (lt : s<t) (bound : t<2^k) :
    ∃ j>target e i k, view e i s j≠view e i t j := by
  obtain ⟨r,z,H⟩ := Ruler.decompose (t-s) (by omega)
  have small : r<k := by
    apply Nat.lt_of_not_ge
    intro big
    have lo : 2^k≤2^r := Nat.pow_le_pow_right (by decide) big
    have a : 2^r≤2^r*(2*z+1) := by rw [Nat.mul_succ];omega
    omega
  have near := e.increasing (show i+r<i+k by omega)
  refine ⟨e.ray (i+r),by unfold target Train.ray;omega,?_⟩
  have b : 2^i*t=2^i*s+2^(i+r)*(2*z+1) := by
    rw [Nat.pow_add,Nat.mul_assoc,←H,←Nat.mul_add,Nat.add_sub_of_le (by omega)]
  rw [view,view,b,flipOdd]
  simp

variable {m x : Row} {u : Bool} {i k : Nat}

/-- The zero phase requires no precomputed choice of a control
function. An arbitrary raw target and all deeper cells are allowed. -/
theorem ready (h : Aligned x m u (target (machine m u) i k)) :
    Record (machine m u) i k 0 (frame x 322) := by
  intro j hj
  rw [view_zero,loaded,h.same _ _ hj]

/-- Each new physical target value supplies the old bit for the next
controlled update. The state below this ray is unrestricted. -/
theorem physical (h : Aligned x m u (target (machine m u) i k)) (n : Nat) :
    let e := machine m u
    let j := target e i k
    let y := frame x (322+e.spacing i*n)
    Record e i k n y ∧
    y j=(x j ^^ prepare j ^^ parity (select e i k) 0 n) ∧
    frame y (e.spacing i) j=(y j ^^ select e i k n) := by
  dsimp only
  rw [add]
  have a := advance (ready h) n
  rw [Nat.zero_add] at a
  exact ⟨a,by rw [act (ready h),h.load (below _ _ (i+k))],(step a).2⟩

end Rule30.Quad.Hidden.Control
