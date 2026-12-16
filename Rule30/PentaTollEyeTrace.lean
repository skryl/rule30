import Rule30.PentaTollEyeVariation

/-! The nonperiodicity obstruction holds for the complete
one-cell movies. Sampling is used only to prove this. -/
namespace Rule30.Penta.Toll.Eye
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false

def Aperiodic (w : Nat → Bool) :=
  ∀t p,0<p → ∃i,t≤i ∧ w (i+p)≠w i

theorem Varies.aperiodic {w : Nat → Bool} (v : Varies w) : Aperiodic w := by
  intro t p a
  obtain ⟨j,n,l,_,r⟩ := v t p
  obtain ⟨i,g,_,b⟩ := r p a (Nat.le_refl _)
  exact ⟨i,by omega,b⟩

theorem Aperiodic.unsample {w z : Nat → Bool} (v : Aperiodic w)
    (a b d : Nat) (p : 0<d) (e : ∀j,0<j → w j=z (d*j+a-b)) : Aperiodic z := by
  intro t r l
  obtain ⟨j,g,h⟩ := v (t+b+1) r l
  have s := Nat.le_mul_of_pos_left j p
  have y : t≤d*j+a-b := by omega
  have m : d*(j+r)+a-b=d*j+a-b+r*d := by
    rw [Nat.mul_add,Nat.mul_comm d r]
    omega
  rw [e _ (by omega),e _ (by omega),m] at h
  apply Classical.byContradiction
  intro k
  have c (n : Nat) : z (d*j+a-b+r*n)=z (d*j+a-b) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,←Nat.add_assoc]
      have f : z (d*j+a-b+r*n+r)=z (d*j+a-b+r*n) :=
        Decidable.byContradiction (fun q => k ⟨_,by omega,q⟩)
      exact f.trans ih
  exact h (c d)

def Changing (x : Row) (i : Int) := Aperiodic (fun t => run x t i)

theorem Ordered.changing {Q : Type} {u : Station.Driver Q} {x : Row}
    (o : Ordered u x) (e : u.fits x) (g : Grows u) :
    Changing x (-1) ∧ Changing x 4 ∧ Changing x 220 := by
  obtain ⟨a,b⟩ := o.varies e g
  have p : 0<period := by unfold period;decide
  have l := Nat.mul_pos p u.pos
  refine ⟨b.aperiodic.unsample 8 0 period p (fun _ _ => rfl),?_,?_⟩
  · apply a.aperiodic.unsample 0 0 (period*u.D) l
    intro j _
    rw [Nat.mul_assoc]
    exact (u.register e j).1.symm
  apply a.aperiodic.unsample 0 344 (period*u.D) l
  intro j f
  rw [Nat.mul_assoc]
  exact u.contactTime j f

end Rule30.Penta.Toll.Eye
