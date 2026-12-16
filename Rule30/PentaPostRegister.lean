import Rule30.PentaPostEcho

/-! One target per crossing already defeats any fixed finite number
of online states. State updates and the output function may use the
absolute date. The starting state may even depend on the entire row. -/
namespace Rule30.Penta.Post
set_option Elab.async false

structure Meter (m : Nat) where
  code : Row → Nat → Nat
  bound : ∀ x d, code x d<m
  step : ∀ ⦃x y d⦄, Clear x → Bounded x → Clear y → Bounded y →
    code x d=code y d → trace x d=trace y d → code x (d+1)=code y (d+1)

def Agree (x y : Row) (D n : Nat) := ∀d,D≤d → d≤n → trace x d=trace y d

variable {m k D n : Nat} {x y : Row}

theorem Meter.forward (b : Meter m)
    (a : Clear x) (f : Bounded x) (c : Clear y) (g : Bounded y)
    (e : b.code x D=b.code y D) (l : D≤n) (u : Agree x y D n) :
    b.code x n=b.code y n := by
  induction n with
  | zero => simpa [show D=0 by omega] using e
  | succ n ih =>
    by_cases h : D=n+1
    · exact h ▸ e
    exact b.step a f c g (ih (by omega) (fun i p q => u i p (by omega))) (u n (by omega) (by omega))

theorem clash (p : 0<k) (cut : Nat) (code : Row → Nat → Nat)
    (b : ∀x d,code x d<m) :
    let D := cut+2*k+m
    ∃ x y n, Clear x ∧ Bounded x ∧ Clear y ∧ Bounded y ∧
      D≤n ∧ n≤D+m ∧ code x D=code y D ∧ Agree x y D n ∧
      run x (n+k) ↑k ≠ run y (n+k) ↑k := by
  let D := cut+2*k+m
  let z (i : Nat) := Echo.row D (2*k+i)
  obtain ⟨i,j,r,s,e⟩ := Cascade.duplicate m (fun i => code (z i) D) (fun _ => b _ _)
  refine ⟨z i,z j,D+i,Echo.clear _ _,Echo.bounded _ _,Echo.clear _ _,Echo.bounded _ _,
    Nat.le_add_right ..,Nat.add_le_add_left (by omega) _,e,?_,?_⟩
  · intro d l u
    change D≤d at l
    have w : d≤2*D := by unfold D at *;omega
    exact (Echo.dark (j:=2*k+i) (by omega) l w).trans
      (Echo.dark (j:=2*k+j) (by omega) l w).symm
  · unfold z
    have h : 2*k+j≤D := by unfold D;omega
    rw [Nat.add_assoc,Echo.frontier (j:=2*k+i) (by omega) (by omega) _ (by omega) (by omega),
      Echo.frontier h (by omega) _ (by omega) (by omega),
      decide_eq_true (by omega),decide_eq_false (by omega)]
    decide

theorem east (p : 0<k) (cut : Nat) (b : Meter m) (output : Nat → Nat → Bool → Bool) :
    ¬∀x,Clear x → Bounded x → ∀d≥cut,
      output d (b.code x d) (trace x d)=run x (d+k) ↑k := by
  intro h
  obtain ⟨x,y,n,a,f,c,g,l,_,e,u,z⟩ := clash p cut b.code b.bound
  have v : cut≤n := by omega
  apply z
  rw [←h _ a f _ v,←h _ c g _ v,b.forward a f c g e l u,u _ l (Nat.le_refl n)]

theorem ahead (p : 0<k) (cut : Nat) (b : Meter m) (mask : Nat → Nat → Bool) :
    ¬∀x,Clear x → Bounded x → ∀d≥cut,
      mask d (b.code x d)=polarity (trace x) d (d+k) := by
  intro h
  apply east p cut b (fun d s q => q ^^ mask d s)
  intro x a f d l
  rw [h x a f d l,←read,exact a,show ↑(d+k)-(d:Int)=↑k by omega]

end Rule30.Penta.Post
