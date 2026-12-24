import Rule30.CouplerStripeSelectBankVoteLayout

/-! The first sender output reaches the enable input of
a receiver that has just emitted its own stored bit. Two cells
of the later row are the next two counter inputs. -/
namespace Rule30.WriteChain.Select.Bank.Vote
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxHeartbeats 3600000
abbrev Trace := Nat → Nat → Bool

def event (f : Trace) (j v : Nat) (q : Bool) :=
  f v j=q ∧ f (v+1) (j+3)=false ∧ f (v+1) (j+4)=true ∧
  f (v+2) (j+3)=q ∧ f (v+2) (j+4)=q ∧ f (v+2) (j+5)=true ∧
  f (v+3) (j+5)=(!q)

def point (f : Trace) (t : Nat) :=
  let z := f (t+1) 30 || (f (t+1) 29 && f (t+1) 31)
  let e := f (t+1) 29 ^^ z
  (z ^^ Latch.pin t,e,e && (f (t+1) 27 ^^ z))

def after (f : Trace) :=
  (f 14 30 || (f 14 29 && f 14 31)) ^^ Latch.pin 13

def profile (f : Trace) (p q r : Bool) :=
  event f 3 0 q ∧ event f 27 11 (!r) ∧
  f 11 25=(!q) ∧ f 11 26=false ∧ f 12 25=p ∧ f 12 26=false ∧
  point f 10=(r,true,false) ∧ point f 11=(r,false,false) ∧
  point f 12=(r,q,q && p) ∧ after f=choice p q r ∧
  ((f 14 30=false ∧ f 14 31=true) ↔ q=true) ∧
  (q=true → event f 27 13 (high p q r)) ∧
  f 15 31=high p q r ∧ f 15 33=low q r

def packed (z p q r : Bool) (t i : Nat) :=
  (Select.evolve (word z p q r) t).testBit (i-2*t)

theorem verified (z p q r : Bool) (v : valid z q r) :
    profile (packed z p q r) p q r := by
  unfold valid at v
  unfold profile event
  decide +revert +kernel

end Rule30.WriteChain.Select.Bank.Vote
