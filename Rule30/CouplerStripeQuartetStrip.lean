import Rule30.CouplerStripeQuartetHigh
import Rule30.CouplerStripeQuartetGate

/-! Every one of the first eight cells after the tap is high
somewhere in each bounded interval. This keeps successive controllers
disjoint and supplies a uniform convergence bound. -/
namespace Rule30.WriteChain.Quartet
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

variable {x : Row} {k : Int} {s t P : Nat}

theorem Source.fourth (h : Source x s k P) (z : P%6=2 ∨ P%6=4) :
    Often x s (k+4) P := by
  apply Often.ofLow
  intro u l w
  obtain ⟨t,a,b,e⟩ := h.matching z u l
  have r (n : Nat) (i : t+1≤n) (j : n≤t+2) :
      ray x n (k+2)=ray x n (k+3) := by
    have y := beforeLow (w n (by omega) (by omega)) (w (n+1) (by omega) (by omega))
    rwa [show k+4-2=k+2 by omega,show k+4-1=k+3 by omega] at y
  have f := r (t+1+1) (by omega) (by omega)
  rw [h.read (by omega),Carrier.advance x (t+1) (k+3),show k+3-2=k+1 by omega,
    show k+3-1=k+2 by omega,h.stays (by omega),←r (t+1) (by omega) (by omega),
    h.read (by omega),e] at f
  exact (show ∀a : Bool,a≠localRule true a a by decide) _ f

theorem Source.fifth (h : Source x s k P) : Often x s (k+5) P := by
  apply Often.ofLow
  intro u l w
  have r (t : Nat) (a : u≤t) (b : t≤u+2) :
      ray x t (k+3)=ray x t (k+4) := by
    have e := beforeLow (w t (by omega) (by omega)) (w (t+1) (by omega) (by omega))
    rwa [show k+5-2=k+3 by omega,show k+5-1=k+4 by omega] at e
  have f (t : Nat) (a : u≤t) (b : t≤u+1) :
      ray x t (k+3)=true ∧ ray x (t+1) (k+3)=false := by
    have e := r (t+1) (by omega) (by omega)
    rw [Carrier.advance,Carrier.advance x t (k+4),show k+3-2=k+1 by omega,
      show k+3-1=k+2 by omega,show k+4-2=k+2 by omega,show k+4-1=k+3 by omega,
      h.stays (by omega),←r t a (by omega)] at e
    rw [Carrier.advance,show k+3-2=k+1 by omega,
      show k+3-1=k+2 by omega,h.stays (by omega)]
    exact (show ∀a b : Bool,localRule true a b=localRule a b b →
      b=true ∧ localRule true a b=false by decide) _ _ e
  have y := (f u (by omega) (by omega)).2
  rw [(f (u+1) (by omega) (by omega)).1] at y
  contradiction

theorem Source.lit (h : Source x s k P) (z : P%6=2 ∨ P%6=4)
    (i : Int) (a : k<i) (b : i≤k+8) : Often x s i P := by
  rcases show i=k+1 ∨ i=k+2 ∨ i=k+3 ∨ i=k+4 ∨ i=k+5 ∨ i=k+6 ∨ i=k+7 ∨ i=k+8 by
    omega with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun u l => ⟨u,by omega,by omega,h.stays l⟩
  · exact h.second
  · exact h.third
  · exact h.fourth z
  · exact h.fifth
  · intro u l
    obtain ⟨t,g,w,e⟩ := h.complete z u l true true
    exact ⟨t,by omega,by omega,(Prod.mk.inj e).1⟩
  · intro u l
    obtain ⟨t,g,w,e⟩ := h.complete z u l true true
    exact ⟨t,by omega,by omega,(Prod.mk.inj e).2⟩
  intro u l
  obtain ⟨t,g,w,e⟩ := (h.complete z).branches u l true
  exact ⟨t+1,by omega,by omega,e.2.1⟩

end Rule30.WriteChain.Quartet
