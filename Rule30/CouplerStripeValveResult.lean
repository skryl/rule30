import Rule30.CouplerStripeValveClock
import Rule30.CouplerStripeValveSplit

/-! Two literal inputs, a phase-compiled command list, a
repeating physical gate and a growing interior in the same field.
The command list specifies a subsequence of the physical writes. -/
namespace Rule30.WriteChain.Valve
open Strip (stripe high low alternating)
open Halo (Start Rim Near Mark Span)
open Abacus
open Bridge
open Forge (focus)
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Coupler.Stripe (ray Tail)

structure Operates (n a : Nat) (v : Mode) (f : Nat → Bool) : Prop where
  commands : Stream n a v f
  loading : ∀d q, Start (device n a v d q) (Forge.endAt n a 1)
  shape : ∀d q, Span (run (device n a v d q) 4) (Forge.endAt n a 1+4-marker v d q)
  flight : ∀d q,∀t<Forge.charge n a,∀m : Nat,
    gateAt (device n a v d q) v (cycle n a*m+(4+t)) q false
  selected : ∀r<count v n,∃t,t+2<cycle n a ∧ ∀d q m,
    gateAt (device n a v d q) v (cycle n a*m+t) q (f r)
  renewal : ∀d q, Forge.Ongoing (device n a v d q)
  blind : ∀d q,∀h t k : Nat,
    let x := device n a v d q
    ∃s b c : Nat,t<s ∧ b+k<c ∧ Span (run x t) b ∧ Span (run x s) c ∧
      ∀u : Nat,Tail (ray x (s+u)) (ray x (t+u)) (-↑h)

theorem operates (n : Nat) (v : Mode) (f : Nat → Bool) :
    Operates n (compiled n v f) v f := by
  have h := compile n v f
  exact ⟨h,start _ _ _,spacing _ _ _,fun d q t l m => repeated (clocked _ _ _ d q t l) m,
    h.forever,ongoing _ _ _,separation _ _ _⟩

theorem programmable (m : Nat) :
    ∃v : Mode,m≤count v (2*m) ∧ ∀f,Operates (2*m) (compiled (2*m) v f) v f := by
  obtain ⟨v,h⟩ := sufficient m
  exact ⟨v,h,operates _ _⟩

theorem fixedLocation : ∃v : Mode,∀m : Nat,∃n : Nat,
    m≤count v n ∧ ∀f,Operates n (compiled n v f) v f := by
  obtain ⟨v,h⟩ := unbounded
  refine ⟨v,fun m => ?_⟩
  obtain ⟨n,l⟩ := h m
  exact ⟨n,l,operates _ _⟩

end Rule30.WriteChain.Valve
