import Rule30.BobbinRelayRailTwinStageTurnGatedParityBankReport

/-!
Select a common patch size below twice the count range, with a bias divisible by the entire desired power of two.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- A precomputation depending only on the requested width. The first
component is the size correction and the second is the quotient. -/
def prep : Nat → Nat × Nat
  | 0 => (0,348)
  | n+1 =>
    let k := prep n
    if k.2%2=0 then (k.1,k.2/2)
    else (k.1+2^n,(k.2+22939)/2)

def extent (n : Nat) := (prep n).1+2^n

theorem tuned (n : Nat) :
    22939*(prep n).1+348=2^n*(prep n).2 ∧ (prep n).1<2^n := by
  induction n with
  | zero => exact ⟨rfl,by decide⟩
  | succ n ih =>
    obtain ⟨e,f⟩ := ih
    rw [prep]
    generalize prep n=k at *
    split
    · rename_i l
      dsimp only
      refine ⟨?_,?_⟩
      · rw [e,Nat.pow_succ,Nat.mul_assoc,show 2*(k.2/2)=k.2 by omega]
      rw [Nat.pow_succ,Nat.mul_two]
      omega
    rename_i l
    dsimp only
    refine ⟨?_,?_⟩
    · rw [Nat.pow_succ,Nat.mul_assoc,
        show 2*((k.2+22939)/2)=k.2+22939 by omega,Nat.mul_add (2^n),←e,
        Nat.mul_add 22939,Nat.mul_comm 22939 (2^n)]
      omega
    rw [Nat.pow_succ,Nat.mul_two]
    omega

theorem dimensions (n : Nat) : 2^n≤extent n ∧ extent n<2^(n+1) := by
  rw [extent,Nat.pow_succ,Nat.mul_two]
  have h := (tuned n).2
  omega

theorem aligned (n : Nat) : 2^n ∣ bias (extent n)+62 := by
  refine ⟨2*(prep n).2+45878,?_⟩
  rw [bias,extent,Nat.mul_add 45878,Nat.mul_add (2^n),←Nat.mul_assoc,
    Nat.mul_comm (2^n) 2,Nat.mul_assoc 2,←(tuned n).1,Nat.mul_comm (2^n) 45878]
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
