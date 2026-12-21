import Rule30.BobbinLogicTailPrimeEpochStreamMask

/-!
The witness table uses one lane per cyclic orbit of programs. The kernel
checks the entire set of words reachable by cyclic rotation at once.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
namespace Field.Pair.Prime.Epoch.Half.Memory.Program.Stream

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 65536

variable {m n k c i z : Nat}

def lane (m z i : Nat) := (z >>> (m*i)) % 65536

def present (m z : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => present m z i ||| (1 <<< lane m z i)

def includeTurns (m z n : Nat) : Nat → Nat
  | 0 => present m z n
  | k+1 =>
      let h := includeTurns m z n k
      h ||| shift h

def turns (c : Nat) : Nat → Nat
  | 0 => c
  | k+1 => turn (turns c k)

private theorem hit (h : (present m z n).testBit c=true) :
    ∃ i, i<n ∧ lane m z i=c := by
  induction n with
  | zero => simp [present] at h
  | succ n ih =>
    rw [present,Nat.testBit_or,Bool.or_eq_true,Nat.shiftLeft_eq,Nat.one_mul,
      Nat.testBit_two_pow,decide_eq_true_eq] at h
    rcases h with h|h
    · obtain ⟨i,a,b⟩ := ih h
      exact ⟨i,by omega,b⟩
    · exact ⟨n,by omega,h⟩

theorem locate (hc : c<65536) (h : (includeTurns m z n k).testBit c=true) :
    ∃ i, i<n ∧ ∃ r, r≤k ∧ turns (lane m z i) r=c := by
  induction k generalizing c with
  | zero =>
    obtain ⟨i,a,b⟩ := hit (show (present m z n).testBit c=true from h)
    exact ⟨i,a,0,by omega,b⟩
  | succ k ih =>
    rw [includeTurns,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨i,a,r,l,e⟩ := ih hc h
      exact ⟨i,a,r,by omega,e⟩
    · obtain ⟨b,hb,f,q⟩ := shifted hc _ h
      obtain ⟨i,a,r,l,e⟩ := ih hb q
      exact ⟨i,a,r+1,by omega,by rw [turns,e,f]⟩

theorem complete (hc : c<65536) (h : includeTurns m z n 15=2^65536-1) :
    ∃ i, i<n ∧ ∃ r, r<16 ∧ turns (lane m z i) r=c := by
  obtain ⟨i,a,r,l,e⟩ := locate hc (by rw [h,Nat.testBit_two_pow_sub_one,decide_eq_true hc])
  exact ⟨i,a,r,by omega,e⟩

end Field.Pair.Prime.Epoch.Half.Memory.Program.Stream
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
