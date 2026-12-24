import Rule30.CouplerStripeValveMount

/-! Use absolute times from the precursor, before any
preparation or loading. At a selected crossing the same three
rays always hold the target, control and incoming bit. -/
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

open Coupler.Stripe (ray)

def age (n a : Nat) := 5+Forge.charge n a
def date (n a k : Nat) := age n a+tick k
def gateAt (x : Row) (v : Mode) (t : Nat) (q p : Bool) :=
  ray x t (guard v)=q ∧ ray x t (source v)=p ∧
    ray x (t+1) (target v)=(ray x t (target v) ^^ (q || p))

theorem frame (n a : Nat) (t : Nat) (j : Int) :
    run (field n a 1) t j=
    run (Forge.plant n a 1) (age n a+t) (↑(age n a)+13+j) := by
  simp only [field,focus,Forge.prepared,Forge.grown,Forge.initial,Forge.shifted,
    ←run_add,Forge.shift]
  rw [show Forge.fixed 1=16 by decide,show port 1=2 by decide]
  congr 1 <;> unfold age <;> omega

theorem window {n k : Nat} (a : Nat) {v : Mode} (l : k<width n)
    (u : lane k=v.val) :
    let z := Forge.plant n a 1
    let t := date n a k
    ray z t (target v)=before (field n a 1) k ∧
    ray z t (guard v)=false ∧ ray z t (source v)=feed n a k ∧
    ray z (t+1) (target v)=result (field n a 1) k ∧
    ray z (t+2) (target v-2)=echo (field n a 1) k := by
  have g := ((active n a 1).write l).pass.1
  rw [frame] at g
  dsimp only [before,result,feed,Bridge.pin,echo,ray,Stripe.offset,date]
  rw [frame,frame,frame,frame,←Nat.add_assoc,←Nat.add_assoc]
  refine ⟨?_,?_,?_,?_,?_⟩
  · congr 1
    unfold target atSite;omega
  · rw [←g]
    congr 1
    unfold guard target atSite;omega
  · congr 1
    unfold source target atSite;omega
  · congr 1
    unfold target atSite;omega
  congr 1
  unfold target atSite;omega

theorem update {x : Row} {t : Nat} {v : Mode} {q p : Bool}
    (c : ray x t (guard v)=q) (h : ray x t (source v)=p) :
    gateAt x v t q p := by
  refine ⟨c,h,?_⟩
  rw [Stripe.onRay,←guard,←source,c,h]
  rfl

end Rule30.WriteChain.Valve
