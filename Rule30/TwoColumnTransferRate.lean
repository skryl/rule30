import Rule30.TwoColumnTransferPrice

/-!
A usable X increase either heads a unit transfer loop or faces
two consecutive Y tests. No bound on the number of labels is used.
-/
namespace Rule30.Two.Column.Path.Transfer
open Reach
open Ray (Table Label State)
open Route (swapped exchange)
variable {m : Nat} {p : Table m} {s : State m} {h b i t : Nat} {q r : Label m}

theorem involution (p : Table m) : swapped (swapped p)=p := by
  funext i
  cases g : p i <;> simp [swapped,g]

theorem pair.flip (g : pair p) : pair (swapped p) :=
  ⟨g.2,by rw [involution];exact g.1⟩

def Rate (p : Table m) (q : Label m) (k : Nat) :=
  (∀ i j, p i=.incX j → p j≠.halt → i=q) ∧
  ∃ j n z, p q=.incX j ∧ p j=.decY n z ∧
    ((k=1 ∧ n=q) ∨ (k=2 ∧ ∃ u v, p n=.decY u v))

theorem rate (u : pair p) (a : Rise p s) (y : 0<s.y) {v : State m}
    (c : Rise (swapped p) v) : ∃ k, Rate p s.pc k := by
  obtain ⟨j,d,l⟩ := a.inc
  obtain ⟨n,z,e⟩ := price u a c d
  have f (i r : Label m) (g : p i=.incX r) (h : p r≠.halt) : i=s.pc :=
    u.1 _ _ _ _ g h d l
  have w : p (step p (step p s)).pc≠.halt := a.running 2 (by omega)
  have t : p (step p (step p (step p s))).pc≠.halt := a.running 3 (by omega)
  have g : s.x<(step p (step p (step p s))).x := a.higher 3 (by omega) (by omega)
  have r : s.x<(step p (step p (step p (step p s)))).x := a.higher 4 (by omega) (by omega)
  simp only [step,d,e,Nat.ne_of_gt y,if_false] at w t g r
  cases b : p n with
  | halt => contradiction
  | incX i =>
    simp only [b] at t
    exact ⟨1,f,j,n,z,d,e,Or.inl ⟨rfl,f _ _ b t⟩⟩
  | decX i j => simp [b] at g
  | decY i k => exact ⟨2,f,j,n,z,d,e,Or.inr ⟨rfl,i,k,b⟩⟩
  | incY i =>
    simp only [b] at t
    obtain ⟨i',c1,c2⟩ := c.inc
    have v1 : p v.pc=.incY i' := by
      cases f : p v.pc <;> simp [swapped,f] at c1 <;> simp [c1]
    have v2 : p i'≠.halt := by intro f;exact c2 (by simp [swapped,f])
    have := uniqueY u.2 v1 v2 b t
    rw [this,b] at v1
    have a' : Rise (swapped (swapped p)) s := by rw [involution];exact a
    obtain ⟨j,k,w⟩ := price u.flip c a' c1
    rw [← Instr.incY.inj v1] at w
    have g0 : p i=.decX j k := by
      cases f : p i <;> simp [swapped,f] at w <;> simp [w]
    simp [b,g0] at r

theorem rates (a : First.atStep p s h) (u : pair p) (l : t≤h)
    (e : s.x+7≤(stateAt p s t).x) (g : s.y+7≤(stateAt p s t).y) :
    ∃ q r k j, Rate p q k ∧ Rate (swapped p) r j := by
  obtain ⟨c,r,y⟩ := rise a u.1 l e
  obtain ⟨v,w,x⟩ := rise (Height.mirror a) u.2 l (by rw [Route.swapped_run];exact g)
  obtain ⟨k,f⟩ := rate u r y w
  obtain ⟨j,b⟩ := rate u.flip w x (s:=v) (v:=c) (by rw [involution];exact r)
  exact ⟨_,_,k,j,f,b⟩

theorem Rate.values {k : Nat} (r : Rate p q k) : k=1 ∨ k=2 := by
  obtain ⟨_,_,_,_,_,⟨h,_⟩|⟨h,_⟩⟩ := r.2 <;> omega

end Rule30.Two.Column.Path.Transfer
