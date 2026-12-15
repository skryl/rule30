import Rule30.CompassCaliperStretch

/-!
Stop on the first meeting. That round starts at the least
power of two reaching the width and ends with twice this
offset. One more round sets the station for the append.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Caliper
open Center (Edge)

variable {x : Row} {e j k l : Int} {W b N : Nat}

theorem doubled (h : Edge x e) (d : e= -2-↑W) (n m : Nat)
    (a : W≤n*2^m) (z : n*2^m<2*W) :
    Scale x (e-↑n) (e-↑(2*(n*2^m))) := by
  induction m generalizing n with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one] at a z ⊢
    have f := stretch h (by omega) 2 n
    rw [decide_eq_true (by omega : -2-↑n≤e)] at f
    exact .found f
  | succ m ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc n (2^m) 2] at a z ⊢
    have u := Nat.le_mul_of_pos_right n (Nat.two_pow_pos m)
    have f := stretch h (by omega) 2 n
    rw [decide_eq_false (by omega : ¬(-2-↑n≤e))] at f
    have p : n*2^m*2=2*n*2^m := by ac_rfl
    rw [p] at a z ⊢
    exact .more f (ih _ a z)

theorem scale (h : Edge x e) (d : e= -2-↑W) (p : ∃ m, N=2^m)
    (a : W≤N) (z : N<2*W) :
    Scale x (e-1) (e-↑(2*N)) := by
  obtain ⟨m,rfl⟩ := p
  simpa using doubled h d 1 m (by simpa) (by simpa)

inductive Reset (x : Row) : Int → Int → Prop
  | done {l} : x l=true → Reset x l l
  | step {l e} : x l=false → Reset x (l+1) e → Reset x l e

theorem Reset.unique (a : Reset x l j) (h : Reset x l k) : j=k := by
  induction a generalizing k with
  | done z => cases h <;> simp_all
  | step z _ ih =>
    cases h with
    | done g => rw [g] at z;contradiction
    | step _ g => exact ih g

theorem reset (h : Edge x e) (a : l≤e) : Reset x l e := by
  induction n : (e-l).toNat generalizing l with
  | zero => rw [show l=e by omega];exact .done h.1
  | succ n ih => exact .step (h.2 _ (by omega)) (ih (by omega) (by omega))

def Station (x : Row) (l : Int) (b : Nat) (j : Int) :=
  ∃ a k f, Reset x l a ∧ Scale x (a-1) k ∧ Stretch x (b/2) k f j

theorem Station.unique (a : Station x l b j) (h : Station x l b k) : j=k := by
  obtain ⟨_,_,_,r,s,t⟩ := a
  obtain ⟨_,_,_,u,v,w⟩ := h
  obtain rfl := r.unique u
  obtain rfl := s.unique v
  exact (t.unique w).2

theorem station (h : Edge x e) (d : e= -2-↑W) (p : ∃ m, N=2^m)
    (a : W≤N) (z : N<2*W) (g : l≤e) (v : 2*(b/2)=b) :
    Station x l b (e-↑(b*N)) := by
  refine ⟨e,_,decide (-2-↑(2*N:Nat)≤e),reset h g,scale h d p a z,?_⟩
  have q : b/2*(2*N)=b*N := by rw [←Nat.mul_assoc,Nat.mul_comm (b/2),v]
  rw [←q]
  exact stretch h (by omega) (b/2) (2*N)

end Rule30.Rotor.Front.Pair.Compass.Caliper
