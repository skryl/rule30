import Rule30.TrackBoundaryTest

namespace Rule30.TrackBoundary
open Ruler (frame)
open Rotor.Front.Pair.Compass.Queue
open TrackChime.Cycle (delta search bound returns)
open ForwardLoom.B75
set_option Elab.async false
variable {x y : Row} {R p n t i j k : Nat} {d a : Int}

theorem multiple (g : frame x p=x) (n : Nat) : frame x (p*n)=x := by
  induction n with
  | zero => rw [Nat.mul_zero,Ruler.origin]
  | succ n ih => rw [Nat.mul_succ,Ruler.add,ih,g]

/-- An equality after a diagonal shift forces every fixed site to become
periodic. The start time is effective, independently of the return time. -/
theorem late (g : West x R) (l : 0<p) (e : frame x p=x)
    (h : 2*(p:Int)+a ≤ (t:Int)) : run x (t+R) a=run x t a := by
  let q := p*(t/p)
  let u := t%p
  have z : q+u=t := Nat.div_add_mod t p
  have b : u<p := Nat.mod_lt _ l
  have f (s : Nat) : run x (q+s) a=run x s (a-↑q) := by
    have w := shifted x q s (a-↑q)
    rw [show frame x q=x from multiple e _,Int.sub_add_cancel] at w
    exact w.symm
  rw [←z,Nat.add_assoc,f,f,Nat.add_comm u R,run_add]
  exact light_cone (fun _ _ _ => g.2 _ (by omega))

def Dynamic (x : Row) (R : Nat) :=
  ∃a : Int,∀m : Nat,∃t≥m,run x (t+R) a≠run x t a

theorem noPeriod (g : West x R) (a : Dynamic x R) (l : 0<p) :
    frame x p≠x := by
  intro e
  obtain ⟨i,w⟩ := a
  obtain ⟨t,h,b⟩ := w (2*↑p+i).toNat
  exact b (late g l e (by omega))

def clock (x : Row) (R p E : Nat) (d : Int)
    (g : West x R) (l : 0<p) (h : ∀i≥d,frame x p i=x i)
    (a : Dynamic x R) : Fast.Clock where
  x := x
  P := p
  E := E
  d := d
  H := h
  B j := index x d (p*2^j) R
  L j := fun v => noPeriod g a (Nat.mul_pos l (Nat.two_pow_pos j))
    ((exact g (returns p h _)).mp v)

theorem location (E j : Nat) (g : West x R) (l : 0<p)
    (h : ∀i≥d,frame x p i=x i) (a : Dynamic x R) (w : 0≤d) :
    -2*↑(p*2^j:Nat)-↑R≤(clock x R p E d g l h a).tap j := by
  let c := clock x R p E d g l h a
  have f : c.distance j≤index x d (p*2^j) R := (Odometer.first_spec (c.delta j) (c.B j)).1
  have e : index x d (p*2^j) R≤limit d (p*2^j) R := (Odometer.first_spec ..).1
  change _≤d-↑(c.distance j)
  unfold limit at e
  omega

end Rule30.TrackBoundary
