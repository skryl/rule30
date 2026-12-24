import Rule30.CouplerStripeRelayKeep

/-! At contact the stored accumulator is a XOR b. In the
next three ticks the two physical registers first restore a and b,
then perform a controlled write and a second write into b. -/
namespace Rule30.WriteChain.Relay
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near Mark)
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

structure Writes (x : Row) (t : Nat) (r s : Bits) : Prop where
  old : ray x t 5=(r.1 ^^ r.2)
  inputs : ray x (t+1) 5=r.1 ∧ ray x (t+1) 6=r.2 ∧ ray x (t+1) 7=s.1
  first : ray x (t+2) 5=(r.1 ^^ (r.2 || s.1))
  controlled : ray x (t+2) 5=(ray x t 5 ^^ ((!r.2) && s.1))
  complement : ray x (t+2) 6=(!r.2) ∧ ray x (t+2) 7=(!s.1)
  joint : ray x (t+2) 8=(s.1 && s.2)
  second : ray x (t+3) 6=(r.2 ^^ (s.1 && !s.2))
  parity : ray x (t+3) 5=(r.1 ^^ !(r.2 ^^ s.1))

theorem compute {x : Row} {t : Nat} {r s : Bits} (h : Held x t r) (p : Packet x t s) :
    Writes x t r s := by
  obtain ⟨a,b⟩ := h
  obtain ⟨c,d,e,f,g,l⟩ := p
  have u : ray x (t+1) 5=r.1 ∧ ray x (t+1) 6=r.2 ∧ ray x (t+1) 7=s.1 ∧
      ray x (t+1) 8=true ∧ ray x (t+1) 9=(!s.1) ∧ ray x (t+1) 10=(s.1 && !s.2) := by
    simp [Stripe.onRay,a,b,c,d,e,f,g,l,localRule]
    cases s.1 <;> cases s.2 <;> simp
  obtain ⟨j,k,m,n,o,w⟩ := u
  have q : ray x (t+2) 5=(r.1 ^^ (r.2 || s.1)) ∧ ray x (t+2) 6=(!r.2) ∧
      ray x (t+2) 7=(!s.1) ∧ ray x (t+2) 8=(s.1 && s.2) := by
    rw [show t+2=t+1+1 from rfl]
    rw [Stripe.onRay _ (t+1) 5,Stripe.onRay _ (t+1) 6,Stripe.onRay _ (t+1) 7,
      Stripe.onRay _ (t+1) 8]
    simp [j,k,m,n,o,w,localRule]
    cases s.1 <;> cases s.2 <;> simp
  obtain ⟨r1,r2,r3,r4⟩ := q
  refine ⟨a,⟨j,k,m⟩,r1,?_,⟨r2,r3⟩,r4,?_,?_⟩
  · rw [a,r1]
    cases r.1 <;> cases r.2 <;> cases s.1 <;> rfl
  · rw [show t+3=t+2+1 from rfl,Stripe.onRay]
    simp [r2,r3,r4,localRule]
    cases r.2 <;> cases s.1 <;> cases s.2 <;> rfl
  rw [show t+3=t+2+1 from rfl,Stripe.onRay]
  simp [r1,r2,r3,localRule]
  cases r.1 <;> cases r.2 <;> cases s.1 <;> rfl

theorem write {p : Code} {i k : Nat} (h : First (tail p i) k) :
    Writes (row p i) (date k) (p i) (p (i+1+k)) :=
  compute (arrives h).1 (arrives h).2

end Rule30.WriteChain.Relay
