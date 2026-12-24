import Rule30.CouplerStripeRelayGate

/-! Two six-tick gates on exact thirteen-site cones. The
incoming variable is the easternmost site in each cone. The
cones require no conditions on the rest of the initial row. -/
namespace Rule30.WriteChain.Relay
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near Mark)
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def blockA (u b c : Bool) : Row := fun j =>
  if j=5 then u else if j=6 then b else if j=17 then c else false

def blockB (b c z : Bool) : Row := fun j =>
  if j=6 then b else if j=15 then c else if j=16 then true else
  if j=17 then !c else if j=18 then z else false

theorem transferA {x : Row} {t : Nat} {u b c : Bool}
    (h : Match (ray x t) (blockA u b c) 5 13) :
    ray x (t+6) 5=(u ^^ ((!b) && c)) := by
  have f : ∀a b c : Bool,ray (blockA a b c) 6 5=(a ^^ ((!b) && c)) := by decide +kernel
  rw [Stripe.rayAdd,Stripe.cone (m:=1) (t:=6) h 5 (by decide) (by decide)]
  exact f u b c

theorem transferB {x : Row} {t : Nat} {b c z : Bool}
    (h : Match (ray x t) (blockB b c z) 6 13) :
    ray x (t+6) 6=(b ^^ (c && z)) := by
  have f : ∀b c z : Bool,ray (blockB b c z) 6 6=(b ^^ (c && z)) := by decide +kernel
  rw [Stripe.rayAdd,Stripe.cone (m:=1) (t:=6) h 6 (by decide) (by decide)]
  exact f b c z

structure Enter (x : Row) (t : Nat) (r s : Bits) : Prop where
  held : Held x t r
  clear : ∀j : Int,7≤j → j<17 → ray x t j=false
  c : ray x t 17=s.1
  high : ray x t 18=true
  low : ray x t 19=(!s.1)
  mask : ray x t 20=(s.1 && s.2)

variable {x : Row} {t : Nat} {r s : Bits}

theorem Enter.first (h : Enter x t r s) :
    Match (ray x t) (blockA (r.1 ^^ r.2) r.2 s.1) 5 13 := by
  intro j a l
  rw [blockA]
  split
  · subst j;exact h.held.1
  split
  · subst j;exact h.held.2
  split
  · subst j;exact h.c
  exact h.clear _ (by omega) (by omega)

theorem Enter.second (h : Enter x t r s) :
    Match (ray x (t+1)) (blockB r.2 s.1 (s.1 && !s.2)) 6 13 := by
  intro j a l
  rw [Stripe.onRay,blockB]
  split
  · subst j
    rw [h.held.2,h.clear _ (by omega) (by omega),h.clear _ (by omega) (by omega)]
    simp [localRule]
  split
  · subst j
    rw [h.clear _ (by omega) (by omega),h.clear _ (by omega) (by omega)]
    simp [h.c,localRule]
  split
  · subst j
    rw [h.clear _ (by omega) (by omega)]
    simp [h.high,localRule]
  split
  · subst j
    simp [h.c,h.high,localRule]
  split
  · subst j
    simp [h.high,h.low,h.mask,localRule]
    cases s.1 <;> cases s.2 <;> rfl
  rw [h.clear _ (by omega) (by omega),h.clear _ (by omega) (by omega),
    h.clear _ (by omega) (by omega)]
  rfl

end Rule30.WriteChain.Relay
