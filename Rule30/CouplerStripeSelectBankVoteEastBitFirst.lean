import Rule30.CouplerStripeSelectBankVoteEastBitMarker

/-! The common date is the first positive match on both
inputs. Its marker at depth 15 excludes an earlier return
whose doubling would have restored that cell as well. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Bit
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Dial

theorem oddFactor {m a b : Nat} (e : 2^m=a*b) (l : b%2=1) : b=1 := by
  induction m generalizing a with
  | zero =>
    have u := Nat.le_of_dvd (by decide : 0<2^0) (show b∣2^0 from e.symm ▸ Nat.dvd_mul_left b a)
    omega
  | succ m ih =>
    have t := congrArg (fun n : Nat => n%2) e
    rw [Nat.pow_succ] at e
    dsimp only at t
    rw [Nat.pow_succ,Nat.mul_mod_left,Nat.mul_mod,l,Nat.mul_one,Nat.mod_mod] at t
    apply ih (a:=a/2)
    rw [show a=2*(a/2) by omega,Nat.mul_assoc] at e
    omega

theorem scale (b : Bool) : Scale (row b) date := by
  obtain ⟨r,h⟩ := least (clock b)
  obtain ⟨n,l,e⟩ := (exactClock h date).mp (clock b)
  by_cases v : n%2=1
  · have y := oddFactor (m:=18) (a:=r) (b:=n) e v
    rw [y,Nat.mul_one] at e
    rw [e]
    exact h
  have q : Cycle (row b) (-15) (r*(n/2)*2) :=
    Cycle.double (show Cycle (row b) (-15+1) (r*(n/2)) from h.clock.2.2.times _)
  rw [Nat.mul_assoc,show n/2*2=n by omega,←e] at q
  have m := (first b).gap.mark
  rw [show Depth.spot 8 true= -15 by decide,q _ (by decide),
    blank (seed b) _ (by decide)] at m
  contradiction

theorem records (b : Bool) :
    Record (row b) date 8 true ∧ Record (row b) (date+date) (next b) false := by
  exact ⟨(exactRecord (seed b) (scale b) (first b)).mpr ⟨0,by rw [pulse,Nat.pow_zero,Nat.mul_one]⟩,
    (exactRecord (seed b) (scale b) (second b)).mpr ⟨1,by rw [pulse,Nat.pow_one,Nat.mul_two]⟩⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Bit
