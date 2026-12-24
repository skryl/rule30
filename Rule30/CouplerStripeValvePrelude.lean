import Rule30.CouplerStripeValveStore

/-! At the start of the free flight, site 16 or 17 holds the
control in the eastbound frame. Its western neighbor already holds
the target or its XOR with the control. The same two literal bits
also produce fixed-site Boolean results and change the first defect. -/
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

private def localRow (v : Mode) (d q : Bool) : Row := fun j =>
  if j=target v then d else if j=guard v then q else Forge.west (Forge.slot 1) j

private theorem same (n a : Nat) (v : Mode) (d q : Bool) :
    Near (device n a v d q) (localRow v d q) 64 := by
  intro j l
  rw [device,localRow,(Forge.left n a 1) _ (by have := Forge.size n a 1;omega)]

private def sample (v : Mode) (d q : Bool) (t j : Nat) :=
  (roll (Center.Reverse.word (localRow v d q) 0 40) t).testBit j

private theorem early : ∀v : Mode,∀d q : Bool,
    let get := sample v d q
    get 4 (19+v.val)=(d ^^ (decide (v.val=1) && q)) ∧ get 4 (20+v.val)=q ∧
    get 2 17=(!(d ^^ q)) ∧ get 7 19=(d ^^ q) ∧ get 8 21=(!(d && q)) ∧
    get 10 17=(d || q) ∧ get 10 22=(!(d || q)) ∧ get 13 19=(d && q) := by
  decide +kernel

private theorem check (n a : Nat) (v : Mode) (d q : Bool) (t j : Nat)
    (l : t+j≤39) :
    run (device n a v d q) t j=sample v d q t j := by
  let z := Center.Reverse.word (localRow v d q) 0 40
  have h := same n a v d q
  have p : Patch (device n a v d q) 0 z 39 := by
    constructor
    · intro i u
      rw [h i (by omega),localRow,if_neg (by unfold target;omega),
        if_neg (by unfold guard target;omega),Forge.west,if_pos (by omega)]
    intro i u
    rw [stage,h _ (by omega)]
    dsimp [z]
    rw [Center.word_bit _ _ (by omega),Int.zero_add]
  have b := (p.later t (by omega)).east j (by omega)
  simpa only [stage,Int.natCast_zero,Int.mul_zero,Int.zero_add] using b

theorem prelude (n a : Nat) (v : Mode) (d q : Bool) :
    let y := device n a v d q
    ray y 4 (target v)=(d ^^ (decide (v.val=1) && q)) ∧ ray y 4 (guard v)=q ∧
    run y 2 17=(!(d ^^ q)) ∧ run y 7 19=(d ^^ q) ∧ run y 8 21=(!(d && q)) ∧
    run y 10 17=(d || q) ∧ run y 10 22=(!(d || q)) ∧ run y 13 19=(d && q) := by
  have h := early v d q
  dsimp only [ray,Stripe.offset]
  rw [show target v+↑(4:Nat)=↑(19+v.val:Nat) by unfold target;omega,
    show guard v+↑(4:Nat)=↑(20+v.val:Nat) by unfold guard target;omega]
  dsimp only at h
  rw [←check n a _ _ _ 4 (19+v.val) (by omega),←check n a _ _ _ 4 (20+v.val) (by omega),
    ←check n a _ _ _ 2 17 (by omega),←check n a _ _ _ 7 19 (by omega),
    ←check n a _ _ _ 8 21 (by omega),←check n a _ _ _ 10 17 (by omega),
    ←check n a _ _ _ 10 22 (by omega),←check n a _ _ _ 13 19 (by omega)] at h
  exact h

def marker (v : Mode) (d q : Bool) := if d then 14 else if q then 14+v.val else 17

private theorem lead : ∀v : Mode,∀d q : Bool,∀i : Fin 18,
    i.val≤marker v d q →
      (sample v d q 4 i.val=stripe i.val ↔ i.val<marker v d q) := by decide +kernel

theorem spacing (n a : Nat) (v : Mode) (d q : Bool) :
    Span (run (device n a v d q) 4) (Forge.endAt n a 1+4-marker v d q) := by
  have s := Forge.size n a 1
  have g : marker v d q≤17 := by unfold marker;cases d <;> cases q <;> simp <;> omega
  have z (i : Nat) (l : i≤marker v d q) :
      run (device n a v d q) 4 i=stripe i ↔ i<marker v d q := by
    rw [check _ _ _ _ _ _ _ (by omega)]
    exact lead v d q ⟨i,by omega⟩ l
  have h := start n a v d q
  refine ⟨marker v d q,Forge.endAt n a 1+4,⟨?_,?_⟩,h.1.future 4,by omega⟩
  · intro j l
    by_cases r : j<0
    · have w (t : Nat) : ∀i≤(2:Int)*↑(0:Nat),run (device n a v d q) t i=stripe i := by
        induction t with
        | zero => exact fun _ e => h.2.2.2.1 _ (by omega)
        | succ t ih => exact Duplex.advance ih
      exact w 4 _ (by omega)
    have y := (z j.toNat (by omega)).mpr (by omega)
    rwa [show (↑j.toNat:Int)=j by omega] at y
  exact fun e => Nat.lt_irrefl _ ((z _ (Nat.le_refl _)).mp e)

end Rule30.WriteChain.Valve
