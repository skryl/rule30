import Rule30.GridRevisitMajorityTrailLag

/-!
A trit port on an arbitrary Rule 30 row. Each additional ray can at most double a periodic input's return time. The return already holds on a finite interval and needs no assumptions on the later orbit.
-/
namespace Rule30.Grid.Revisit.Majority.Trail.Window
open Ruler (frame)
set_option maxHeartbeats 3500000
set_option Elab.async false

variable {x y : Row} {j : Int} {a b c d i k p r s t w : Nat}

def periodic (x : Row) (j : Int) (p a t : Nat) :=
  ∀r,a≤r → r+p<t → port x j r=port x j (r+p)

def bound (p w : Nat) := p*2^w

theorem twice (p w : Nat) : bound p (w+1)=bound p w+bound p w := by
  unfold bound
  rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]

theorem doubled (h : ∀k<r,control x j (s+k) i=control x j (s+r+k) i) :
    cell x j s i=cell x j (s+(r+r)) i := by
  have same (d : Nat) (e : d≤r) :
      (cell x j (s+d) i ^^ cell x j (s+r+d) i)=
      (cell x j s i ^^ cell x j (s+r) i) := by
    induction d with
    | zero => rfl
    | succ d u =>
      rw [←Nat.add_assoc,←Nat.add_assoc,advance,advance,h d (by omega),
        ←u (by omega)]
      exact (by decide : ∀a b c : Bool, ((a ^^ c) ^^ (b ^^ c))=(a ^^ b)) _ _ _
  have f := same r (Nat.le_refl _)
  rw [←Nat.add_assoc]
  exact (by decide : ∀a b c : Bool,(b ^^ c)=(a ^^ b) → a=c) _ _ _ f

theorem repeated (h : periodic x j p a t) (w : Nat) (l : a≤s) (u : s+bound p w≤t) :
    ∀i<w,cell x j s i=cell x j (s+bound p w) i := by
  induction w generalizing s with
  | zero => intro i k;omega
  | succ w ih =>
    rw [twice] at u ⊢
    have phase (k : Nat) (d : k<bound p w) :
        port x j (s+k)=port x j (s+k+bound p w) := by
      have part (b : Nat) (hb : p*b≤bound p w) :
          port x j (s+k)=port x j (s+k+p*b) := by
        induction b with
        | zero => rw [Nat.mul_zero,Nat.add_zero]
        | succ b e =>
          rw [Nat.mul_succ] at hb ⊢
          rw [←Nat.add_assoc]
          exact (e (by omega)).trans (h _ (by omega) (by omega))
      exact part _ (Nat.le_refl _)
    intro i e
    by_cases z : i<w
    · rw [←Nat.add_assoc]
      exact (ih l (by omega) _ z).trans (ih (by omega) (by omega) _ z)
    have e : i=w := by omega
    subst i
    apply doubled
    intro k d
    rw [show s+bound p w+k=s+k+bound p w by omega]
    exact local_control (phase k d) (ih (by omega) (by omega))

theorem resume (m : 2≤w) (h : periodic x j p a t)
    (l : a≤s) (u : s+bound p w≤t) :
    port x (j-↑w) s=port x (j-↑w) (s+bound p w) :=
  from_cells m (fun _ e _ => repeated h w l u _ e)

theorem stop (m : 2≤w) (h : periodic x j p a (s+bound p w))
    (g : periodic y j p a (s+bound p w))
    (change : port x (j-↑w) s≠port y (j-↑w) s)
    (later : port x (j-↑w) (s+bound p w)=port y (j-↑w) (s+bound p w)) : s<a := by
  by_cases r : s<a
  · exact r
  have hx := resume m h (by omega : a≤s) (Nat.le_refl _)
  have hy := resume m g (by omega : a≤s) (Nat.le_refl _)
  exact (change (hx.trans (later.trans hy.symm))).elim

/-- If one variable trit block starts at a, the next repeated suffix starts at b,
and the output variation is transient, its last difference lies strictly
inside the original block, after allowing for the propagation lag. -/
theorem contract (m : 2≤w) (c : common x y j w) (u : quiet x y j a)
    (h : periodic x j p b (t+bound p w)) (g : periodic y j p b (t+bound p w))
    (d : port x (j-↑w) t≠port y (j-↑w) t)
    (later : port x (j-↑w) (t+bound p w)=port y (j-↑w) (t+bound p w)) :
    a+w/2≤t ∧ t<b :=
  ⟨lag m c u d,stop m h g d later⟩

end Rule30.Grid.Revisit.Majority.Trail.Window
