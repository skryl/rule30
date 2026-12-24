import Rule30.CouplerStripeSpliceProgram

/-! The pre-write interface depends only on the two receiver
bits. The two sparse input addresses and all data after the first
occupied pair can be absent from the interface description. -/
namespace Rule30.WriteChain.Splice
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def writeTime (k : Nat) := date k+2

def drive (r : Bits) (t : Nat) : Bits :=
  if t<6 then (ray (Relay.front r) t 5,ray (Relay.front r) t 6)
  else if t%2=0 then (r.1 ^^ r.2,r.2) else r

variable {p : Code} {i k : Nat}

private theorem startup (h : First (Relay.tail p i) k) :
    Match (Relay.row p i) (Relay.front (p i)) 5 (2+2*6) := by
  have b := h.ahead
  have l := h.positive
  intro j a r
  by_cases u : j=5
  · rw [u,(Relay.literal p i).1];rfl
  by_cases v : j=6
  · rw [v,(Relay.literal p i).2.1];rfl
  rw [Relay.suffix p i _ (by omega),b _ (by unfold origin;omega),
    Relay.front,if_neg u,if_neg v]

theorem history (h : First (Relay.tail p i) k) :
    Drives (Relay.row p i) 5 (drive (p i)) (writeTime k) := by
  intro t l
  change (ray _ t 5,ray _ t 6)=_
  rw [drive]
  by_cases g : t<6
  · have e := Stripe.cone (m:=2) (t:=t) (a:=5) (x:=Relay.row p i)
      (y:=Relay.front (p i)) (fun j a b => startup h j a (by omega))
    rw [if_pos g,e 5 (by decide) (by decide),e 6 (by decide) (by decide)]
  rw [if_neg g]
  unfold writeTime date at l
  let m := (t-6)/2
  by_cases even : t%2=0
  · have e := Relay.stored h m (by unfold m;omega)
    rw [if_pos even,show t=6+2*m by unfold m;omega,e.1,e.2]
  rw [if_neg even]
  by_cases a : t=date k+1
  · have v := (Relay.write h).inputs
    rw [a,v.1,v.2.1]
  unfold date at a
  have s : m<3*k := by unfold m;omega
  have e := (Relay.stored h m (Nat.le_of_lt s)).advance (Relay.waiting h m s)
  rw [show t=6+2*m+1 by unfold m;omega,e.1,e.2.1]

def result (r s : Bits) := r.1 ^^ (r.2 || s.1)

theorem value (h : First (Relay.tail p i) k) :
    ray (Relay.row p i) (writeTime k) 5=result (p i) (p (i+1+k)) :=
  (Relay.write h).first

end Rule30.WriteChain.Splice
