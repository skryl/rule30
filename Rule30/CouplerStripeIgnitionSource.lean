import Rule30.CouplerStripeIgnitionLoad

/-! A ten-site inverse gate anywhere in the past suffices
to exclude every period of the evolving word. Its backward motion
cannot agree with that of a hypothetical equal-width return. -/
namespace Rule30.WriteChain.Ignition
open Strip
open Halo (Near Mark)
open Valve (Mode target guard device)
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Free (w : Word) := ∀s t : Nat,evolve w s=evolve w t → s=t

variable {u w : Word}

theorem bits {x : Row} {i : Nat} (h : Paint x i w) (j n : Nat) :
    Center.Reverse.word x (2*↑i+1+↑j) n=packed w j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [Center.Reverse.word,packed,h.2,show (2:Int)*↑i+1+↑j+1=2*↑i+1+↑(j+1:Nat) by omega,ih]

theorem freeOfGate (h : normal w) (g : Stripe.Form (packed w 0 10)) : Free w := by
  have z (n : Nat) (p : 0<n) (e : evolve w n=w) : False := by
    have b := running w n
    have r := width w n
    rw [e] at b r
    have c : Stripe.Gate (run (seed w) n) stripe (2*↑(place w n)+1) := by
      refine ⟨alternating,low _,fun i l => b.1 i (by omega),?_⟩
      have a := bits b 0 10
      rw [Int.natCast_zero,Int.add_zero] at a
      rwa [a]
    exact (Stripe.rewind c).first.2 ((started w).1 _ (by omega))
  intro s t e
  rcases Nat.lt_trichotomy s t with l|l|l
  · rw [show t=(t-s)+s by omega,add] at e
    exact False.elim (z (t-s) (by omega) (retained (h.always _) h e.symm))
  · exact l
  rw [show s=(s-t)+t by omega,add] at e
  exact False.elim (z (s-t) (by omega) (retained (h.always _) h e))

theorem Free.later (h : Free w) (r : Nat) : Free (evolve w r) := by
  intro s t e
  rw [←add,←add] at e
  have := h _ _ e
  omega

def look (v : Mode) (d q : Bool) :=
  if d && q then (if v.val=0 then 10 else 8) else 3

def source (v : Mode) (d q : Bool) := rewind (word v d q) (look v d q)

theorem ancestor : ∀v : Mode,∀d q : Bool,(d || q)=true →
    let y := source v d q
    trim y=y ∧ (packed y 0 10=0xf1 ∨ packed y 0 10=0x171) ∧
    evolve y (look v d q)=word v d q := by decide +kernel

theorem active {v : Mode} {d q : Bool} (p : (d || q)=true) : Free (word v d q) := by
  obtain ⟨l,g,r⟩ := ancestor v d q p
  rw [←r]
  exact (freeOfGate l g).later _

end Rule30.WriteChain.Ignition
