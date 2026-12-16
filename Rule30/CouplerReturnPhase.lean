import Rule30.CouplerReturnRenew
import Rule30.CouplerTrailAlign

/-! The queue period and selected rank are both dyadic. A single
interval of 33 consecutive multiples contains exactly one legal
appointment for each possible initial launch age. -/
namespace Rule30.Coupler.Return
open HiddenTile.Ivy.Fifo (Word line)
open DoubleRelay.Bobbin
open Weave (Machine Stops)
open Track (machine thin)
set_option maxHeartbeats 470000
set_option exponentiation.threshold 640
set_option maxRecDepth 10000
set_option Elab.async false

variable {P w : Word} {q h : Nat} {b : Bool}
open Rotor.Front.Pair.Compass
open Queue.Flare.Focus.Path (state live)
open Weave (clock)
open Queue (Panel panel launch body install)

def power (P : Word) := (Queue.data (prog P)).length+2-3+1+4
def rank (q h : Nat) := 3*index q h+1
def inv (n : Nat) := 2^(10-n%10)
def residue (m j e : Nat) := (inv j*(e+2*inv m))%33

theorem period (P : Word) : (panel (prog P)).P=2^power P := by
  change 2*2^((Queue.data (prog P)).length+2-3)*2^4=_
  rw [Nat.mul_comm 2 (2^_),←Nat.pow_succ,←Nat.pow_add];rfl

theorem powered (j : Nat) : 2^j*inv j%33=1 := by
  rw [inv,←Nat.pow_add,show j+(10-j%10)=10*(j/10)+10 by omega,
    Corridor.Trail.repeatMod]

theorem restore (j x : Nat) : 2^j*(inv j*x)%33=x%33 := by
  rw [←Nat.mul_assoc,Nat.mul_mod,powered,Nat.one_mul,Nat.mod_mod]

theorem congruent (m j e k : Nat) (l : k%33=residue m j e) :
    (2^m*(2^j*k))%33=(2^m*e+2)%33 := by
  have y : 2^j*k%33=(e+2*inv m)%33 := by
    rw [Nat.mul_mod,l,residue,←Nat.mul_mod,restore]
  rw [Nat.mul_mod,y,←Nat.mul_mod,Nat.mul_add,Nat.add_mod,
    Nat.mul_comm 2 (inv m),restore,←Nat.add_mod]

theorem remove (j x y : Nat) (h : (2^j*x)%33=(2^j*y)%33) :
    x%33=y%33 := by
  have z (k : Nat) : inv j*(2^j*k%33)%33=k%33 := by
    rw [Nat.mul_mod,Nat.mod_mod,←Nat.mul_mod,←Nat.mul_assoc,Nat.mul_comm (inv j),
      Nat.mul_assoc,restore]
  rw [←z x,h,z]

theorem unique (m j e k : Nat) : (2^m*(2^j*k))%33=(2^m*e+2)%33 ↔ k%33=residue m j e := by
  refine ⟨fun v => ?_,congruent m j e k⟩
  have u : residue m j e%33=residue m j e := Nat.mod_mod _ _
  have z := remove m _ _ (v.trans (congruent m j e _ u).symm)
  exact (remove j _ _ z).trans u

theorem diff (m j e f : Nat) (l : e%33≠f%33) : residue m j e≠residue m j f := by
  intro h
  have t := congruent m j e (residue m j e) (Nat.mod_mod _ _)
  rw [h,congruent m j f (residue m j f) (Nat.mod_mod _ _)] at t
  have z (u v : Nat) (a : (u+2)%33=(v+2)%33) : u%33=v%33 := by omega
  exact l (remove m _ _ (z _ _ t.symm))

end Rule30.Coupler.Return
