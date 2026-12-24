import Rule30.CouplerStripeSelectBankVoteTrackMeet

/-! After contact the same token follows the
westbound pair until the first failure. It then reverses to
the east at the observed marker cell. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Track
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

inductive Ride (x : Row) : Nat → Int → Nat → Int → Bool → Prop
  | stop {t : Nat} {i : Int} {a : Bool}
      (miss : ¬Both x t i) (side : Rule30.run x t (i+1)=(!a)) :
      Ride x t i t (i+↑a.toNat) a
  | west {t v : Nat} {i w : Int} {a : Bool} (h : Both x t i)
      (next : Ride x (t+1) (i-1) v w a) : Ride x t i v w a

def Trip (x : Row) (s k j : Nat) (b : Bool) :=
  Ride x (s+k) (↑s-↑k) (s+j) (post j b (s+j)) b

variable {x : Row} {s k j n t u v : Nat} {i r w : Int} {a b : Bool}

theorem endUnique (h : Ride x t i u r a) (g : Ride x t i v w b) :
    u=v ∧ r=w ∧ a=b := by
  induction h with
  | stop miss side =>
    cases g with
    | stop _ e =>
      have z := Bool.not_inj (side.symm.trans e)
      rw [z]
      exact ⟨rfl,rfl,rfl⟩
    | west y _ => exact False.elim (miss y)
  | west h _ ih =>
    cases g with
    | stop miss _ => exact False.elim (miss h)
    | west _ z => exact ih z

theorem unique (h : Trip x s k j a) (g : Trip x s k n b) : j=n ∧ a=b := by
  obtain ⟨e,_,z⟩ := endUnique h g
  exact ⟨by omega,z⟩

theorem finish (h : Depth.Scan (right x s) true j b) : Trip x s j j b := by
  rw [Trip,show post j b (s+j)=↑s-↑j+↑b.toNat by unfold post Depth.spot;omega]
  apply Ride.stop
  · rw [pair,h.stop]
    decide
  have e := h.side
  rw [Depth.physical,show (↑s:Int)+1-↑j=↑s-↑j+1 by omega] at e
  exact e

theorem ride (h : Depth.Scan (right x s) true j b) (l : 0<k) (u : k≤j) :
    Trip x s k j b := by
  generalize d : j-k=n
  induction n generalizing k with
  | zero =>
    rw [show k=j by omega]
    exact finish h
  | succ n ih =>
    apply Ride.west
    · exact (pair ..).mpr (h.early _ l (by omega))
    have g := ih (k:=k+1) (by omega) (by omega) (by omega)
    rw [Trip,show s+(k+1)=s+k+1 by omega,
      show (↑s:Int)-↑(k+1:Nat)=↑s-↑k-1 by omega] at g
    exact g

end Rule30.WriteChain.Select.Bank.Vote.Track
