import Rule30.BobbinRelayRailTwinStageTurnGatedParityBankSplit

/-!
At a strictly increasing family of rays one extra block of pulses complements the bit and restores every earlier ray.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

theorem pair (m r : Nat) :
    Split (cycle (r+2^m)) (cycle r) (tap m) := by
  rw [identity]
  exact (first m).walk _

theorem cross (m r : Nat) :
    cycle (r+2^m) (tap m)=(!cycle r (tap m)) := by
  have e := (pair m r).head
  cases p : cycle (r+2^m) (tap m) <;> cases q : cycle r (tap m) <;> simp [p,q] at e ⊢

theorem restore (m r : Nat) (j : Nat) (l : j≤tap m) :
    cycle (r+2^(m+1)) j=cycle r j := by
  rw [Nat.pow_succ,Nat.mul_two,←Nat.add_assoc]
  rcases Nat.eq_or_lt_of_le l with a|a
  · rw [a,cross,cross,Bool.not_not]
  rw [(pair m (r+2^m)).same _ a,(pair m r).same _ a]

theorem rising (m : Nat) : tap m<tap (m+1) := by
  apply Nat.lt_of_not_ge
  intro h
  exact (pair (m+1) 0).head (restore m 0 _ h)

theorem monotone {m n : Nat} (e : m≤n) : tap m≤tap n := by
  induction e with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (Nat.le_of_lt (rising _))

theorem growth (m : Nat) : tap 0+m≤tap m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    have g := rising m
    omega

theorem unbounded (i : Nat) : ∃m,i<tap m :=
  ⟨i+1,Nat.lt_of_lt_of_le (by omega) (growth (i+1))⟩

theorem written {m r N i j : Nat} (u : i≤N) (v : j≤N) (c : Bool)
    (l : r+2^m≤pulses N i j) :
    Split (layer (initial N i j c) (start (r+2^m)))
      (layer (initial N i j c) (start r)) (tap m) := by
  rw [entered u v c l,entered u v c (Nat.le_trans (Nat.le_add_right r _) l)]
  exact pair m r

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
