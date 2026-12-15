import Rule30.DoubleLiveLadderRedirect

/-!
Every loaded empty-X checkpoint admits arbitrarily late copies.
Waiting a full period of the last data bit preserves every read.
This supplies the spatial and temporal separation used by the
single-cell intervention theorem.
-/
namespace Rule30.Two.Ladder
open Ruler (frame add)
open LiveCycle (view Quiet)

variable {x : Row} {r : Nat → Int} {i j n t k : Nat}

theorem Window.again (h : Window r x i n true 0) (m : Nat) :
    ∃ d, m≤d ∧ Window r (beat x d) i n true 0 := by
  let p := i+n+2
  let d := P p*m
  have e (j : Nat) (l : j<p) (u : Nat) : beat (beat x d) u (r j)=beat x u (r j) := by
    rw [←combine,Nat.add_comm,beat,Nat.mul_add,show 310*d=310*2^p*m by
      unfold d P;rw [Nat.mul_assoc]]
    exact h.field.rays.right p _ m (h.field.rays.earlier l)
  have l : i<p := by unfold p;omega
  refine ⟨d,Nat.le_mul_of_pos_left m (Nat.two_pow_pos _),h.field.after _,
    h.enough,h.odd,h.room,h.short,h.valid,?_,?_,?_⟩
  · exact ⟨fun u b => by rw [e _ l,h.raw.1 _ b],by rw [e _ l,h.raw.2]⟩
  · intro j b
    rw [e _ (by unfold p;omega),h.mass _ b]
  intro b
  have g := h.mirror b
  exact ⟨fun u c => by rw [←combine,e _ l,combine,g.1 _ c],
    by rw [←combine,e _ l,combine,g.2]⟩

theorem intervention (i j n m : Nat) (a : 2≤n) (b : n%2=1) :
    ∃ r t k, m≤t ∧ Window r (frame (install i j) t) k n true 0 ∧
      let d := gap k n
      let y := redirect (install i j) t (r k)
      let z := run (install i j) (t+310*d)
      let v := view (run y (310*(d-1))) ↑(t+310*d:Nat)
      Quiet y ∧ Rightmost v (view z ↑(t+310*d:Nat)) (r k) ∧
        Rel ⟨.back false,0,n⟩ z ∧
        ∃ w, w<2^(n+1) ∧ Rel ⟨.drain,n,0⟩ (run y (310*((d-1)+P (k+1)*w))) := by
  obtain ⟨r,g⟩ := (tail i j).field
  rw [←encoded] at g
  obtain ⟨k,t,_,_,f⟩ := g.load n 0 a b
  obtain ⟨u,l,h⟩ := f.sweep.2.again (m+endTime i j+(-(r k)).toNat+12)
  rw [←combine,←combine] at h
  change Window r (frame (install i j) (310*(t+(high n+u)))) k n true 0 at h
  exact ⟨r,_,k,by omega,h,h.redirected (by omega) (by omega)⟩

end Rule30.Two.Ladder
