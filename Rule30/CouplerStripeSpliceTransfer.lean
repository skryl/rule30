import Rule30.CouplerStripeSpliceLayout

/-! The physical relay write becomes the literal input of a
fresh countdown. The complete suffix after it is a new payload. -/
namespace Rule30.WriteChain.Splice
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def box (p : Code) (i k m w : Nat) := field (p i) k m w (Relay.row p i)
def payload (x : Row) (k m w : Nat) :=
  gather (run x (writeTime k)) (↑(pin m)+1) (span k w)

variable {p : Code} {i k : Nat}

theorem switch (m w : Nat) (h : First (Relay.tail p i) k) :
    run (box p i k m w) (writeTime k) (pin m)=result (p i) (p (i+1+k)) := by
  have a := throughout (p i) k m w (Relay.row p i) (writeTime k)
    (by omega) 0 (by decide) (by decide)
  rw [Int.add_zero,Int.add_zero,ray,offset,show source k m+↑(writeTime k)=↑(pin m) by
    unfold source;omega,value h] at a
  exact a

theorem transfer (m w : Nat) (h : First (Relay.tail p i) k) :
    let x := box p i k m w
    run x (writeTime k)=seed (arm m (result (p i) (p (i+1+k))) (payload x k m w)) := by
  have a := planned (y:=seed (arm m false [])) (common (p i) k m w (Relay.row p i))
    (forced m w h)
  have b := (east (p i) k m w (Relay.row p i)).future (writeTime k)
  rw [show source k m+↑(writeTime k)=↑(pin m) by unfold source;omega] at a
  rw [show source k m+↑(span k w)+1+↑(writeTime k)=↑(pin m)+1+↑(span k w) by
    unfold source;omega] at b
  exact loaded a (switch m w h) b

theorem finite (m w : Nat) (h : First (Relay.tail p i) k) :
    let x := box p i k m w
    Stripe.Gate x stripe (1-4*↑(writeTime k)) ∧ Ended x (source k m+↑(span k w)+1) := by
  refine ⟨Stripe.rewind (t:=writeTime k) ?_,east ..⟩
  rw [transfer m w h]
  exact (stamped _ _ _).2.2.1

theorem fixed (m w : Nat) (h : First (Relay.tail p i) k) :
    let x := box p i k m w
    let v := payload x k m w
    let b := run x (writeTime k) (pin m)
    v.length=span k w ∧ run x (writeTime k)=seed (arm m b v) := by
  dsimp only
  rw [switch m w h]
  exact ⟨gatherSize ..,transfer m w h⟩

end Rule30.WriteChain.Splice
