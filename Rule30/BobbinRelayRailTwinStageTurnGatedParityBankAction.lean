import Rule30.BobbinRelayRailTwinStageTurnGatedParityBankControl

/-!
Both choices at the same rank on a single run. Two adjacent full blocks suffice regardless of the starting phase.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {N i j m r : Nat} {c : Bool}

theorem action (u : i≤N) (v : j≤N) (c : Bool) (h : 1≤m)
    (e : r+2^m+2^m≤pulses N i j) :
    ∃w<15*2^m,Write (initial N i j c) (start r+w) (start (r+2^m)+w) (tap m) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  have q : 2≤tap (1+n) := Nat.le_trans (by decide) (deep (by omega))
  have s := (written u v c (Nat.le_trans (Nat.le_add_right _ _) e)).head
  have p : 15*2^(1+n)=2*(15*2^n) := by
    rw [Nat.add_comm 1 n,Nat.pow_succ,Nat.mul_comm (2^n) 2,←Nat.mul_assoc]
    rw [show 15*2=2*15 by decide,Nat.mul_assoc]
  rw [start_add,p] at s
  obtain ⟨w,l,d⟩ := free q s
  rw [←p] at l
  exact ⟨w,l,write q d (together u v c e w (Nat.le_of_lt l))⟩

theorem many (N : Nat) (i j : Nat) (u : i≤N) (v : j≤N) (c : Bool) :
    ∀m≥1,∀r,r+2^(m+1)≤pulses N i j →
      ∃w<15*2^m,Write (initial N i j c) (start r+w) (start (r+2^m)+w) (tap m) := by
  intro m h r e
  rw [Nat.pow_succ,Nat.mul_two,←Nat.add_assoc] at e
  exact action u v c h e

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
