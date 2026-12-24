import Rule30.CouplerStripeSelectBankVoteRecord
import Rule30.CouplerStripeSelectBankVotePacked

/-! Only the eastern data at and above ray zero are
required. The calculation in the right-moving frame determines
all the sampled cells of the west-moving receiver. -/
namespace Rule30.WriteChain.Select.Bank.Vote
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Switch.Register (right)

def sample (x : Row) (t i : Nat) := ray x t i
attribute [local irreducible] Carrier.ray Switch.Register.right sample

variable {x : Row} {z p q r : Bool}

theorem cell (h : Loaded x z p q r) (t i : Nat) (a : 2*t≤i) :
    sample x t i=packed z p q r t i := by
  have y := read h t (i-2*t)
  rw [Switch.Register.west,show (↑(i-2*t:Nat):Int)+2*↑t=i by omega] at y
  unfold sample packed
  exact y

theorem eventEq {f g : Trace} (h : ∀t i,2*t≤i → f t i=g t i) (j t : Nat) (k : 2*t+1≤j)
    (b : Bool) : event f j t b=event g j t b := by
  rw [event,event,h t j (by omega),h (t+1) (j+3) (by omega),h (t+1) (j+4) (by omega),
    h (t+2) (j+3) (by omega),h (t+2) (j+4) (by omega),h (t+2) (j+5) (by omega),
    h (t+3) (j+5) (by omega)]

theorem pointEq {f g : Trace} (h : ∀t i,2*t≤i → f t i=g t i) (t : Nat) (l : t≤12) :
    point f t=point g t := by
  rw [point,point,h (t+1) 30 (by omega),h (t+1) 29 (by omega),h (t+1) 31 (by omega),
    h (t+1) 27 (by omega)]

theorem track (h : Loaded x z p q r) (v : valid z q r) : profile (sample x) p q r := by
  have e := cell h
  rw [profile,eventEq e 3 0 (by decide),eventEq e 27 11 (by decide),
    e 11 25 (by decide),e 11 26 (by decide),e 12 25 (by decide),e 12 26 (by decide),
    pointEq e 10 (by decide),pointEq e 11 (by decide),pointEq e 12 (by decide),
    after,e 14 30 (by decide),e 14 29 (by decide),e 14 31 (by decide),
    eventEq e 27 13 (by decide),e 15 31 (by decide),e 15 33 (by decide)]
  exact verified _ _ _ _ v

end Rule30.WriteChain.Select.Bank.Vote
