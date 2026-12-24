import Rule30.CouplerStripeSelectBankVoteTrackPath

/-! One tick after contact the token knows whether
this is the same slot, the immediately deeper slot, or a skip
to a still greater depth. These tests use neighboring raw cells. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Track
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

def moving (x : Row) (t : Nat) (i : Int) (a : Bool) :=
  Both x t (i-↑a.toNat)

def adjacent (x : Row) (t : Nat) (i : Int) (a : Bool) :=
  moving x t i a ∧ ¬Both x (t+1) (i-↑a.toNat-1)

variable {x : Row} {s k j u : Nat} {a b : Bool}

theorem order (h : Pivot.Enabled x) (g : Next x u k a s)
    (f : Depth.Scan (right x s) true j b) : k≤j := by
  have z := ((collision ..).mp g.reached).1
  exact (alive h z.1 f).mp z

theorem direction (l : 0<k) (v : k≤j) (h : Depth.Scan (right x s) true j b) :
    moving x (s+k) (post k a (s+k)) a ↔ k<j := by
  rw [moving,show post k a (s+k)-↑a.toNat=↑s-↑k by unfold post Depth.spot;omega,pair]
  by_cases p : k<j
  · exact iff_of_true (h.early _ l p) p
  rw [show k=j by omega,h.stop]
  simp

theorem classifies (l : 0<k) (v : k≤j) (h : Depth.Scan (right x s) true j b) :
    adjacent x (s+k) (post k a (s+k)) a ↔ j=k+1 := by
  rw [adjacent,direction l v h,
    show post k a (s+k)-↑a.toNat-1=↑s-↑(k+1:Nat) by unfold post Depth.spot;omega,
    Nat.add_assoc,pair]
  constructor
  · rintro ⟨r,q⟩
    by_cases e : j=k+1
    · exact e
    exact False.elim (q (h.early _ (by omega) (by omega)))
  intro e
  rw [←e,h.stop]
  exact ⟨by omega,by decide⟩

theorem actual {m : Nat} {p q : Bool} (h : Rise.Branch x m k a p q j b) :
    let t := Rise.pulse (m+1)+k
    adjacent x t (post k a t) a ↔ Rise.signal x (Rise.pulse m) k a p q=true := by
  have l := h.source.scan.scan.address.size
  exact (classifies (by omega) (Nat.le_of_lt h.moves) h.next.scan).trans h.selects

end Rule30.WriteChain.Select.Bank.Vote.Track
