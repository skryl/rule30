import Rule30.CouplerStripeBankHolding
import Rule30.CouplerStripeBankPacket

/-! The first pulse changes at most one register bit relative to a silent run. The difference is exactly the comparison AND the simultaneously restored neighbor. -/
namespace Rule30.WriteChain.Bank
open Duplex (Bits Code First date)
open Rule30.Coupler
open Coupler.Stripe (ray Tail)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {x : Row} {s : Bits} {t : Nat}

theorem Pulse.others (h : Pulse x t s) (i : Int) (l : i<10) (d : i≠8) :
    ray x (t+1) i=ray (idle x) (t+1) i := by
  have u (j : Int) (b : j<10) := held h.waiting j b
  rw [Stripe.onRay,Stripe.onRay,u i l]
  by_cases e : i=9
  · have f : ray x t 11=true := (Prod.mk.inj h.fire).2
    rw [e,show (9:Int)+2=11 by decide,show (9:Int)+1=10 by decide,f,still x t 10 (by decide)]
    change localRule _ _ true=localRule _ true _
    simp [localRule]
  rw [u (i+1) (by omega),u (i+2) (by omega)]

private theorem stepEq (b a q : Bool) :
    localRule b a (!q)=(localRule b a true ^^ (q && !a)) := by decide +revert

theorem Pulse.target (h : Pulse x t s) :
    ray x (t+1) 8=(ray (idle x) (t+1) 8 ^^ (s.1 && ray (idle x) (t+1) 9)) := by
  have a : ray x t 10= !s.1 := (Prod.mk.inj h.fire).1
  have b : ray (idle x) t 10=true := still x t 10 (by decide)
  have f : ray (idle x) (t+1) 9= !ray (idle x) t 9 := by
    rw [Stripe.onRay,show (9:Int)+1=10 by decide,b]
    simp [localRule]
  rw [f,Stripe.onRay,Stripe.onRay,show (8:Int)+2=10 by decide,show (8:Int)+1=9 by decide,a,b,held h.waiting 8 (by decide),
      held h.waiting 9 (by decide)]
  exact stepEq _ _ _

def replaceAt (u : Row) (q : Bool) : Row := fun i =>
  if i=8 then (u i ^^ (q && u 9)) else u i

theorem Pulse.write (h : Pulse x t s) (i : Int) (l : i<10) :
    ray x (t+1) i=replaceAt (ray (idle x) (t+1)) s.1 i := by
  rw [replaceAt]
  split
  · next e => rw [e];exact h.target
  · next d => exact h.others i l d

end Rule30.WriteChain.Bank
