import Rule30.CouplerStripeRelayResult
import Rule30.CouplerStripePrev

/-! Specify a western prefix at a future time using only the two
boundary cells at each earlier tick. The two boundary cells at the
specified time and the whole remaining tail can still carry new data. -/
namespace Rule30.WriteChain.Splice
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def plan (j : Int) (drive : Nat → Bits) : Nat → Row → Row
  | 0,y => y
  | n+1,y =>
    let b := j+↑n
    let z := fun i => if i=b then (drive n).1 else (drive n).2
    plan j drive n (Stripe.prev y z (b+1))

private theorem one (y z : Row) (b : Int) :
    Near (step (Stripe.prev y z b)) y (b-1) := by
  intro i l
  let k := (b-i-1).toNat
  have s : b-↑k-1=i := by unfold k;omega
  rw [step,Stripe.prev,if_neg (by omega),Stripe.prev,if_neg (by omega),
    Stripe.prev,if_neg (by omega),
    show (b-(i-1)).toNat=k+2 by unfold k;omega,
    show (b-i).toNat=k+1 by unfold k;omega,
    show (b-(i+1)).toNat=k by unfold k;omega,Stripe.back,s]
  simp [localRule]

def Drives (x : Row) (j : Int) (drive : Nat → Bits) (u : Nat) :=
  ∀t<u,(ray x t j,ray x t (j+1))=drive t

theorem planned {j : Int} {drive : Nat → Bits} {x y : Row} {u : Nat}
    (p : Near x (plan j drive u y) (j-1)) (d : Drives x j drive u) :
    Near (run x u) y (j+↑u-1) := by
  induction u generalizing y with
  | zero => simpa [run,plan] using p
  | succ n ih =>
    let b := j+↑n
    let z : Row := fun i => if i=b then (drive n).1 else (drive n).2
    let w := Stripe.prev y z (b+1)
    have pre : Near (run x n) w (b-1) :=
      ih (y:=w) p (fun t l => d t (by omega))
    have same : Near (run x n) w (b+1) := by
      intro i l
      by_cases g : i≤b-1
      · exact pre i g
      have a : w i=z i := Stripe.rest i (by omega)
      rw [a]
      unfold z
      rw [←d n (by omega)]
      rcases (show i=b ∨ i=b+1 by omega) with e|e
      · rw [e,if_pos rfl];rfl
      rw [e,if_neg (by omega)]
      change run x n (j+↑n+1)=run x n (j+1+↑n)
      congr 1;omega
    intro i l
    have hi : i≤b+1-1 := by unfold b;omega
    exact (same.after 1 i (by omega)).trans (one y z (b+1) i hi)

end Rule30.WriteChain.Splice
