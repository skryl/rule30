import Rule30.CouplerStripeValvePrelude

/-! A live control selects hold or complement on every tick of
the long flight. The accumulated target is already in use before
the first incoming command reaches the device. -/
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

private theorem blank (n a : Nat) (v : Mode) (d q : Bool) (t : Nat)
    (l : t<Forge.charge n a) (j : Int) (u : 0≤j) (w : j≤1) :
    ray (device n a v d q) (4+t) (source v+j)=false := by
  let i : Int := source v+j+↑t-12
  have p := (Forge.seed n a 1).western
  have z := Forge.charged n a
  have f := Forge.position n a 1
  have c : 2≤i-↑t := by unfold i source target;omega
  have h : i+↑t<↑(origin (Forge.delay n a 1)) := by
    rw [f.1,show origin 1=6 by decide]
    unfold i source target
    omega
  have b := Duplex.shifted (x:=Forge.initial n a 1) (y:=fun _ => false) (d:=0)
    (a:=2) (b:=i+↑t) (fun k g m => by
      rw [Int.zero_add,p k (by omega),Forge.empty,if_neg (by omega),if_neg (by omega)])
    t i (by omega) (by omega)
  have quiet (s : Nat) (x : Int) : run (fun _ => false) s x=false := by
    induction s generalizing x with
    | zero => rfl
    | succ s ih => rw [run,step,ih,ih,ih];rfl
  rw [Int.zero_add,quiet,Forge.initial,Forge.shifted,Forge.shift,←run_add,
    show Forge.fixed 1=16 by decide] at b
  rw [(controlBit n a v d q (4+t)).1 _ (by unfold guard source;omega),
    ray,Stripe.offset,show source v+j+↑(4+t:Nat)=↑(16:Nat)+i by dsimp [i];omega]
  exact b

theorem fixed (n a : Nat) (v : Mode) (d q : Bool) (t : Nat)
    (l : t≤Forge.charge n a) :
    ray (device n a v d q) (4+t) (guard v)=q := by
  induction t with
  | zero => exact (prelude n a v d q).2.1
  | succ t ih =>
    rw [←Nat.add_assoc,Stripe.onRay,ih (by omega),
      show guard v+1=source v+0 by unfold guard source;omega,
      show guard v+2=source v+1 by unfold guard source;omega,
      blank n a v d q t l 0 (by decide) (by decide),
      blank n a v d q t l 1 (by decide) (by decide)]
    cases q <;> rfl

theorem clocked (n a : Nat) (v : Mode) (d q : Bool) (t : Nat)
    (l : t<Forge.charge n a) :
    gateAt (device n a v d q) v (4+t) q false := by
  apply Valve.update (fixed n a v d q t (Nat.le_of_lt l))
  simpa using blank n a v d q t l 0 (by decide) (by decide)

theorem accumulate (n a : Nat) (v : Mode) (d q : Bool) (t : Nat)
    (l : t≤Forge.charge n a) :
    ray (device n a v d q) (4+t) (target v)=
      ((d ^^ (decide (v.val=1) && q)) ^^ (digit t && q)) := by
  induction t with
  | zero => simpa [digit] using (prelude n a v d q).1
  | succ t ih =>
    have e : digit (t+1)=(!digit t) := by
      rw [Bool.eq_iff_iff]
      simp [digit]
      omega
    rw [←Nat.add_assoc,(clocked n a v d q t l).2.2,ih (by omega),e]
    cases q <;> cases digit t <;> simp

end Rule30.WriteChain.Valve
