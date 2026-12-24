import Rule30.CouplerStripeValveRepeat

/-! The recurring target sees identical future inputs while
the distance between the two physical defects tends to infinity.
This holds for an arbitrarily long suffix to its west as well. -/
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

open Coupler.Stripe (ray Tail First)

private theorem boundary {x : Row} {r : Nat} (h : Start x r) (t : Nat) :
    ∃b : Nat,b≤r+t ∧ First (run x t) stripe b := by
  have west (u : Nat) : ∀i≤(2:Int)*↑(0:Nat),run x u i=stripe i := by
    induction u with
    | zero => exact fun _ e => h.2.2.2.1 _ (by omega)
    | succ u ih => exact Duplex.advance ih
  have first (n : Nat) (e : run x t n≠stripe n) :
      ∃b : Nat,b≤n ∧ First (run x t) stripe b := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases g : ∃j : Nat,j<n ∧ run x t j≠stripe j
      · obtain ⟨j,l,a⟩ := g
        obtain ⟨b,d,p⟩ := ih j l a
        exact ⟨b,by omega,p⟩
      refine ⟨n,Nat.le_refl _,?_,e⟩
      intro j u
      by_cases l : j<0
      · exact west t _ (by omega)
      apply Classical.byContradiction
      intro c
      exact g ⟨j.toNat,by omega,by rwa [show (↑j.toNat:Int)=j by omega]⟩
  exact first _ (h.1.future t).1

theorem eventual (n a : Nat) (v : Mode) (d q : Bool) (k : Nat) :
    let x := device n a v d q
    ∃m,∀t≥m,∃b : Nat,k≤b ∧ Span (run x t) b := by
  have h := start n a v d q
  obtain ⟨m,g⟩ := h.deep k
  refine ⟨m,fun t l => ?_⟩
  obtain ⟨i,b,p⟩ := boundary h t
  have u : i≤t-k := by
    apply Classical.byContradiction
    intro w
    exact g t l (fun j e => p.1 _ (by omega))
  have w : k≤t := by
    apply Classical.byContradiction
    intro z
    exact g t l (fun j e => p.1 _ (by omega))
  exact ⟨Forge.endAt n a 1+t-i,by omega,i,Forge.endAt n a 1+t,p,h.1.future t,by omega⟩

def stride (n a h : Nat) := 2^h*cycle n a

theorem indistinguishable (n a : Nat) (v : Mode) (d q : Bool) (h m t : Nat) :
    let x := device n a v d q
    Tail (ray x (stride n a h*m+t)) (ray x t) (-↑h) := by
  let x := device n a v d q
  have s : Tail (ray x (cycle n a)) x 0 := by
    simpa only [Nat.mul_one,Nat.add_zero,Stripe.atZero] using returns n a v d q 1 0
  have g : Tail (ray x (stride n a h)) x (-↑h) := by
    simpa only [Int.zero_sub] using Stripe.stretched s h
  have e : Tail (ray x (stride n a h*m)) x (-↑h) := by
    induction m with
    | zero => rw [Nat.mul_zero,Stripe.atZero];exact fun _ _ => rfl
    | succ m ih =>
      rw [Nat.mul_succ,Stripe.rayAdd]
      exact fun i l => (Stripe.rayTail ih _ i l).trans (g _ l)
  dsimp only
  rw [Stripe.rayAdd]
  exact Stripe.rayTail e _

theorem separation (n a : Nat) (v : Mode) (d q : Bool) (h t k : Nat) :
    let x := device n a v d q
    ∃s b c : Nat,t<s ∧ b+k<c ∧ Span (run x t) b ∧ Span (run x s) c ∧
      ∀u : Nat,Tail (ray x (s+u)) (ray x (t+u)) (-↑h) := by
  have e := start n a v d q
  obtain ⟨j,l,p⟩ := boundary e t
  let b := Forge.endAt n a 1+t-j
  obtain ⟨m,g⟩ := eventual n a v d q (b+k+1)
  have z : 0<stride n a h :=
    Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos (Nat.two_pow_pos _) (by decide))
  have w := Nat.mul_le_mul_right (m+1) z
  rw [Nat.one_mul] at w
  let s := stride n a h*(m+1)+t
  obtain ⟨c,u,r⟩ := g s (by dsimp [s];omega)
  refine ⟨s,b,c,by dsimp [s];omega,by omega,
    ⟨j,Forge.endAt n a 1+t,p,e.1.future t,by dsimp [b];omega⟩,r,fun i => ?_⟩
  dsimp only [s]
  rw [Nat.add_assoc]
  exact indistinguishable n a v d q h (m+1) (t+i)

end Rule30.WriteChain.Valve
