import Rule30.CouplerStripeSpeed
import Rule30.TransitStrideClock
import Rule30.CompassQueueFlareClock

/-! A moving period of the entire row can add only a power of two
to the period of its eastern tail, even though the west is infinite. -/
namespace Rule30.Coupler.Stripe
open Center.Reverse (word short)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x y z : Row} {a b i : Int} {m n t : Nat}

variable {p q : Nat}

theorem stretched (h : Tail (ray x q) x b) (m : Nat) :
    Tail (ray x (2^m*q)) x (b-↑m) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [Nat.pow_succ,Nat.mul_two,Nat.add_mul,rayAdd]
    intro i l
    by_cases j : i=b-↑m-1
    · subst i
      have e := difference (a:=b-↑m-1) (by rw [Int.sub_add_cancel];exact ih :
        Tail (ray x (2^m*q)) x (b-↑m-1+1)) (2^m*q)
      exact (show ∀u v w : Bool, (u ^^ v)=(v ^^ w) → u=w by decide) _ _ _ e
    exact (rayTail ih _ i (by omega)).trans (ih i (by omega))

theorem reduceRay (h : ray x p=x) (t : Nat) : ray x t=ray x (t%p) := by
  have z (u : Nat) : ray x (p*u)=x := by
    induction u with
    | zero => rw [Nat.mul_zero,atZero]
    | succ u ih => rw [Nat.mul_succ,rayAdd,ih,h]
  calc
    _ = ray x (p*(t/p)+t%p) := congrArg _ (by rw [Nat.add_comm,Nat.mod_add_div])
    _ = _ := by rw [rayAdd,z]

theorem dyadic (h : Tail (ray x q) x b) (l : 0<p) (r : ray x p=x) :
    ray x (2^p*q)=x := by
  funext i
  obtain ⟨k,_,e,d⟩ := Transit.Stride.liftPower l (b-i).toNat
  have j : (2^p*q)%p=(2^k*q)%p := by rw [Nat.mul_mod,Nat.mul_mod (2^k),d]
  rw [reduceRay r,j,←reduceRay r]
  exact stretched h k i (by omega)

theorem tailBeat (g : Alt z) (e : Tail x z b) : Tail (ray x 2) x b := by
  intro i l
  rw [rayTail e 2 i l,e i l,ray,offset,run,run,run,g.stable,g.stable]
  exact g.two i

open Rotor.Front.Pair.Compass.Queue.Flare

theorem convert {d : Int} (f : Base x a d) : ∃i,Base x i 47 := by
  let i := a-d-143*((-d).toNat+1)+47
  refine ⟨i,?_⟩
  intro j r
  rw [f j (by unfold i at r;omega)]
  exact same (by unfold i;omega)

theorem incompatible {d : Int} (f : Base x a d) (g : Alt z) (e : Tail x z b)
    (l : 0<p) : ray x p≠x := by
  intro h
  have v := dyadic (tailBeat g e) l h
  obtain ⟨j,k⟩ := convert f
  rw [←Nat.pow_succ] at v
  exact k.changed (p+1) (congrFun v _)

end Rule30.Coupler.Stripe
