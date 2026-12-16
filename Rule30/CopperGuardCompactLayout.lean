import Rule30.CopperGuardCompactCycle
import Rule30.CopperLate

/-!
Every scheduled panel admits a shorter allowance for the receiver.
The same estimate pins a large common western region at every
earlier instant. No assumption on the eastern data is required.
-/
namespace Rule30.Copper.GuardCompact
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Watched.Control (Pair push)

def cost (t : Nat) := 4*(t/17)+t%17
def bound (t : Nat) := 4*(t/17)+16

theorem range (t T : Nat) (l : t≤T) : cost t≤bound T := by unfold cost bound;omega

theorem clock (t : Nat) : cost t%13=t%13 := by unfold cost;omega

theorem cells (t : Nat) : 17*cost t≤4*t+208 := by unfold cost;omega

variable {x y : Row} {d : Int} {T n : Nat}

theorem small (h : Lower (run x T) d 4) : Lower x (d-41*↑T) 4 := by
  induction T generalizing d with
  | zero => simpa only [run,Int.natCast_zero,Int.mul_zero,Int.sub_zero] using h
  | succ t ih =>
    rw [show d-41*↑(t+1:Nat)=d-41-41*↑t by omega]
    exact ih (retreat h)

theorem past (h : Lower (run x T) d 4) : Lower x (d-41*↑(cost T)) 4 := by
  induction T using Nat.strongRecOn generalizing d with
  | ind t ih =>
    by_cases l : t<17
    · rw [show cost t=t by unfold cost;omega]
      exact small h
    have f : Lower (run (run x (t-17)) 17) d 4 := by
      rw [←run_add,Nat.sub_add_cancel (by omega)]
      exact h
    rw [show d-41*↑(cost t)=d-164-41*↑(cost (t-17)) by unfold cost;omega]
    exact ih _ (by omega) (cycle f)

theorem early (h : Lower (run x T) d 4) (t : Nat) (l : t≤T) :
    Lower (run x t) (d-41*↑(cost (T-t))) 4 := by
  apply past
  rw [←run_add,Nat.add_sub_of_le l];exact h

theorem agree (h : Lower (run x T) d 4) (g : Lower (run y T) d 4)
    (t : Nat) (l : t≤T) (i : Int) (a : i≤d-41*↑(cost (T-t))) :
    run x t i=run y t i := by
  let j := (d-41*↑(cost (T-t))-i).toNat
  have u := (early h t l j).trans (early g t l j).symm
  rwa [show d-41*↑(cost (T-t))-↑j=i by unfold j;omega] at u

theorem clean (h : Lower (run x T) d 4) (u : bound T<n) :
    Before x (d-41*↑n) T (4+n) := by
  have g := range T T (Nat.le_refl _)
  have f := Coupler.downstream (past h) (n-cost T)
  rw [show d-41*↑(cost T)-41*↑(n-cost T:Nat)=d-41*↑n by omega] at f
  refine ⟨_,f,by have := clock T;omega,?_⟩
  intro t l
  have r := range (T-t) T (by omega)
  rw [show d-41*↑n=d-41*↑(cost (T-t))-41*↑(n-cost (T-t)-1+1:Nat) by omega]
  exact (early h t (by omega)).far _

theorem shorter (h : Lower (run x T) d 4) (u : 4*T+272<17*n) :
    Before x (d-41*↑n) T (4+n) :=
  clean h (by unfold bound;omega)

end Rule30.Copper.GuardCompact
