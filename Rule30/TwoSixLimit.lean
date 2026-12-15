import Rule30.TwoSixCapacity

/-!
A bounded menu of positive shifts does not fix the exact-return
problem. This includes the self-loop of DECJZ X with X empty and
arbitrary Y. It excludes only exact equality of the entire active
suffix under Rule 30 diagonal passes.
-/
namespace Rule30.Two.Six.Capacity
open Diagonal

def pair (n x y : Nat) := x+n*y

theorem pack {a n b m : Nat} (p : a<n) (q : b<m) : pair n a b<n*m := by
  have e := Nat.mul_le_mul_left n q
  rw [Nat.mul_succ] at e
  unfold pair
  omega

theorem unpack {a b c d n : Nat} (l : a<n) (r : c<n) (h : pair n a b=pair n c d) :
    a=c ∧ b=d := by
  unfold pair at h
  have e := congrArg (fun k => k%n) h
  dsimp only at e
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l,
    Nat.mod_eq_of_lt r] at e
  exact ⟨e,Nat.eq_of_mul_eq_mul_left (by omega : 0<n) (by omega)⟩

theorem menu (T D : Nat) (u : Nat → Tape) (t d : Nat → Nat)
    (l : ∀ x, t x<T) (a : ∀ x, 0<d x) (b : ∀ x, d x≤D)
    (h : ∀ x, Return (u x) (t x) (d x)) :
    ∃ i j, i<j ∧ j≤T*(D*4^D) ∧ u i=u j := by
  let f := fun i => pair T (t i) (pair D (d i-1) (rank (u i) D))
  have v (i : Nat) : d i-1<D := by have := a i;have := b i;omega
  have k (i : Nat) : f i<T*(D*4^D) := pack (l i) (pack (v i) (size _ _))
  obtain ⟨i,j,r,s,e⟩ := Cascade.duplicate _ f k
  obtain ⟨eq,e⟩ := unpack (l i) (l j) e
  obtain ⟨m,n⟩ := unpack (v i) (v j) e
  have p : d i=d j := by have := a i;have := a j;omega
  have y := h i
  rw [eq,p] at y
  exact ⟨i,j,r,s,unique (a j) y (h j) (fun w g => read n w (Nat.lt_of_lt_of_le g (b j)))⟩

def loop : Unit → Instr Unit := fun q => .decX q q

theorem cannot_shift (f : Config Unit → Tape) (t d : Config Unit → Nat)
    (T D : Nat) (l : ∀ c, t c<T) (a : ∀ c, 0<d c) (b : ∀ c, d c≤D)
    (h : ∀ c i, powers (f c) (t c) (d c+i)=f (Two.step loop c) i) :
    ∃ x y : Nat, x<y ∧ y≤T*(D*4^D) ∧ f ⟨(),0,x⟩=f ⟨(),0,y⟩ := by
  let c := fun x => (⟨(),0,x⟩ : Config Unit)
  exact menu T D (fun x => f (c x)) (fun x => t (c x)) (fun x => d (c x))
    (fun x => l _) (fun x => a _) (fun x => b _) (fun x i => h _ i)

end Rule30.Two.Six.Capacity
