import Rule30.CouplerStripeValveMap

/-! The accumulator and guard both retain their original one-bit
distinctions at every tick. These are paired ordinary initial
conditions. No cell is overwritten during evolution. -/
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

theorem dataBit (n a : Nat) (v : Mode) (q : Bool) (t : Nat) :
    let x := device n a v false q
    let y := device n a v true q
    Tail (ray y t) (ray x t) (target v+1) ∧
      ray y t (target v)=(!ray x t (target v)) := by
  let x := device n a v false q
  let y := device n a v true q
  have p : Tail y x (target v+1) := by
    intro j l
    dsimp only [x,y]
    rw [device,device,if_neg (by omega),if_neg (show j≠target v by omega)]
  have g := Stripe.difference p t
  dsimp only [x,y] at g
  rw [(literal n a v true q).1,(literal n a v false q).1] at g
  exact ⟨Stripe.rayTail p t,
    (show ∀u w : Bool,(u ^^ w)=(true ^^ false) → u=(!w) by decide) _ _ g⟩

theorem controlBit (n a : Nat) (v : Mode) (d q : Bool) (t : Nat) :
    let x := Forge.plant n a 1
    let y := device n a v d q
    Tail (ray y t) (ray x t) (guard v+1) ∧
      ray y t (guard v)=(q ^^ ray x t (guard v)) := by
  let x := Forge.plant n a 1
  let y := device n a v d q
  have p : Tail y x (guard v+1) := by
    intro j l
    exact (literal n a v d q).2.2 j (by unfold guard at l;omega) (by omega)
  have g := Stripe.difference p t
  have h : x (guard v)=false := by
    dsimp [x]
    rw [←unaltered n a v]
    exact (literal n a v false false).2.1
  rw [h,show y (guard v)=q from (literal n a v d q).2.1] at g
  exact ⟨Stripe.rayTail p t,
    (show ∀u w q : Bool,(u ^^ w)=(q ^^ false) → u=(q ^^ w) by decide) _ _ _ g⟩

theorem gate {n k : Nat} (a : Nat) {v : Mode} (d q : Bool) (l : k<width n)
    (u : lane k=v.val) :
    gateAt (device n a v d q) v (date n a k) q (feed n a k) := by
  have p := window a l u
  have c := controlBit n a v d q (date n a k)
  apply Valve.update
  · rw [c.2,p.2.1,Bool.xor_false]
  rw [c.1 _ (by unfold source guard;omega)]
  exact p.2.2.1

theorem admits {n k : Nat} (a : Nat) {v : Mode} (d : Bool) (l : k<width n)
    (u : lane k=v.val) :
    let t := date n a k
    let direct := device n a v d false
    let masked := device n a v d true
    (ray direct (t+1) (target v)=ray direct t (target v) ↔ feed n a k=false) ∧
      ray masked (t+1) (target v)=(!ray masked t (target v)) := by
  have p := (gate a d false l u).2.2
  have q := (gate a d true l u).2.2
  dsimp only
  rw [p,q]
  simp
  exact (show ∀a b : Bool,(a ^^ b)=a ↔ b=false by decide) _ _

end Rule30.WriteChain.Valve
