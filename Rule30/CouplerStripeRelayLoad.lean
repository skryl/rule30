import Rule30.CouplerStripeRelaySuffix

/-! The two literal cells form a reversible local code by
tick six. One empty following slot protects this initialization. -/
namespace Rule30.WriteChain.Relay
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near Mark)
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Held (x : Row) (t : Nat) (s : Bits) :=
  ray x t 5=(s.1 ^^ s.2) ∧ ray x t 6=s.2

def front (s : Bits) : Row := fun j =>
  if j=5 then s.1 else if j=6 then s.2 else base j

private theorem init : ∀a b : Bool,
    ray (front (a,b)) 6 5=(a ^^ b) ∧ ray (front (a,b)) 6 6=b := by decide +kernel

theorem loaded {p : Code} {i k : Nat} (h : First (tail p i) k) :
    Held (row p i) 6 (p i) := by
  have b := h.ahead
  have l := h.positive
  have e : Match (row p i) (front (p i)) 5 (2+2*6) := by
    intro j a r
    by_cases u : j=5
    · rw [u,(literal p i).1];rfl
    by_cases v : j=6
    · rw [v,(literal p i).2.1];rfl
    rw [suffix p i _ (by omega),b _ (by unfold origin;omega),front,if_neg u,if_neg v]
  have g := Stripe.cone (m:=2) (t:=6) e
  have z := init (p i).1 (p i).2
  exact ⟨(g 5 (by decide) (by decide)).trans z.1,
    (g 6 (by decide) (by decide)).trans z.2⟩

def Empty (x : Row) (t : Nat) := ray x t 7=false ∧ ray x t 8=false ∧
  ray x t 9=false ∧ ray x t 10=false

theorem Held.advance {x : Row} {s : Bits} {t : Nat} (p : Held x t s) (e : Empty x t) :
    ray x (t+1) 5=s.1 ∧ ray x (t+1) 6=s.2 ∧ Held x (t+2) s := by
  have a : ray x (t+1) 5=s.1 := by
    rw [Stripe.onRay,p.1,show (5:Int)+1=6 by decide,p.2,show (5:Int)+2=7 by decide,e.1]
    simp [localRule]
  have b : ray x (t+1) 6=s.2 := by
    rw [Stripe.onRay,p.2,show (6:Int)+1=7 by decide,e.1,show (6:Int)+2=8 by decide,e.2.1]
    simp [localRule]
  have c : ray x (t+1) 7=false := by
    rw [Stripe.onRay,e.1,show (7:Int)+1=8 by decide,e.2.1,show (7:Int)+2=9 by decide,e.2.2.1]
    rfl
  have d : ray x (t+1) 8=false := by
    rw [Stripe.onRay,e.2.1,show (8:Int)+1=9 by decide,e.2.2.1,show (8:Int)+2=10 by decide,e.2.2.2]
    rfl
  refine ⟨a,b,?_,?_⟩
  · rw [show t+2=t+1+1 from rfl,Stripe.onRay,a,show (5:Int)+1=6 by decide,b,
      show (5:Int)+2=7 by decide,c]
    simp [localRule]
  rw [show t+2=t+1+1 from rfl,Stripe.onRay,b,show (6:Int)+1=7 by decide,c,
    show (6:Int)+2=8 by decide,d]
  simp [localRule]

end Rule30.WriteChain.Relay
