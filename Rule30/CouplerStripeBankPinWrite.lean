import Rule30.CouplerStripeBankPin

/-! A bare incoming bit suffices for the target and the neighboring control. Even a completely arbitrary eastern continuation cannot change the write. -/
namespace Rule30.WriteChain.Bank
open Duplex (Bits Code First date)
open Rule30.Coupler
open Coupler.Stripe (ray Tail)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Pin

variable {x : Row} {t : Nat} {c d : Bool}

theorem signal (h : Plane x t c d) (l : 0<t) (j : Nat) (u : j≤t) :
    ray x j 11=true ↔ j=t ∧ (c || d)=true := by
  rcases Nat.eq_or_lt_of_le u with e|b
  · subst j
    have f : ray x t 11=(c || d) := (Prod.mk.inj (arrived h l)).2
    simp [f]
  have f : ray x j 11=false := (Prod.mk.inj (waiting h j b)).2
  simp [f,Nat.ne_of_lt b]

theorem safe (h : Plane x t c d) (l : 0<t) (i : Int) (u : i<10) (e : i≠8) :
    ray x (t+1) i=ray (idle x) (t+1) i := by
  have v (j : Int) (z : j<10) := held (waiting h) j z
  rw [Stripe.onRay,Stripe.onRay,v _ u]
  by_cases q : i=9
  · have f := Prod.mk.inj (arrived h l)
    have b : ray (idle x) t 10=true := still x t 10 (by decide)
    rw [q,show (9:Int)+1=10 by decide,show (9:Int)+2=11 by decide,f.1,f.2,b]
    cases c <;> simp [localRule]
  rw [v (i+1) (by omega),v (i+2) (by omega)]

theorem incoming (h : Plane x t c d) (l : 0<t) :
    ray x (t+1) 8=(ray (idle x) (t+1) 8 ^^ (c && ray (idle x) (t+1) 9)) := by
  have a : ray x t 10= !c := (Prod.mk.inj (arrived h l)).1
  have b : ray (idle x) t 10=true := still x t 10 (by decide)
  have f : ray (idle x) (t+1) 9= !ray (idle x) t 9 := by
    rw [Stripe.onRay,show (9:Int)+1=10 by decide,b]
    simp [localRule]
  rw [f,Stripe.onRay,Stripe.onRay,show (8:Int)+2=10 by decide,show (8:Int)+1=9 by decide,
    a,b,held (waiting h) 8 (by decide),held (waiting h) 9 (by decide)]
  exact (show ∀b a c : Bool,localRule b a (!c)=(localRule b a true ^^ (c && !a)) by decide) _ _ _

def Aligned (x : Row) (t w : Nat) :=
  ∀i,range w i → ray (idle x) (t+1) i=x i

theorem complete {w : Nat} (h : Plane x t c d) (l : 0<t) (e : Aligned x t w)
    (i : Int) (u : range w i) :
    ray x (t+1) i=replaceAt x c i := by
  by_cases v : i=8
  · subst i
    rw [incoming h l,e _ u,e 9 (by unfold range at *;omega)]
    rfl
  rw [safe h l _ u.2 v,e _ u,replaceAt,if_neg v]

end Pin

end Rule30.WriteChain.Bank
