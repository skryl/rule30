import Rule30.BobbinLogicTailPrimeEpochForkTruth

/-!
There is a direct Toffoli write into the third protected cell on
the very next tick. Six ticks implement an ordinary two-bit
increment on the last two inputs to the bank. The selector C is
retained and can change locations without changing the count law.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
open Rule30.Carrier (ray Agree)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000


namespace Bank

private theorem proof : ∀c d e : Bool,
    let n := far c
    let w := word c d e
    w%2^122=state c d ∧ (address c)<width ∧ n<width ∧
    w.testBit (address c)=d ∧ w.testBit n=e ∧
    w.testBit (n-1)=false ∧ w.testBit (n-2)=(c && d) ∧
    Covers (motion (exactBand width w) 6) width (word c (!d) (e ^^ d)) := by
  unfold Covers
  decide +kernel

variable {x : Row} {c d e : Bool}

theorem low (h : Holds x width (word c d e)) : Holds x 122 (state c d) :=
  h.trim (by decide) (proof c d e).1

theorem tick (h : Holds x width (word c d e)) :
    Holds (ray x 6) width (word c (!d) (e ^^ d)) :=
  h.later (by decide) (proof c d e).2.2.2.2.2.2.2

theorem carry (h : Holds x width (word c d e)) :
    let j := (↑(far c):Int)
    x (address c)=d ∧ x j=e ∧ x (j-1)=false ∧ x (j-2)=(c && d) ∧
    ray x 1 j=(e ^^ (c && d)) := by
  obtain ⟨_,a,b,f,g,u,v,_⟩ := proof c d e
  have l : 2≤far c := by cases c <;> decide
  have h₀ : x (address c)=d := (h.known _ a).trans f
  have h₁ : x (far c)=e := (h.known _ b).trans g
  have h₂ : x (↑(far c)-1)=false := by
    rw [show (↑(far c):Int)-1=↑(far c-1:Nat) by omega,h.known _ (by omega),u]
  have h₃ : x (↑(far c)-2)=(c && d) := by
    rw [show (↑(far c):Int)-2=↑(far c-2:Nat) by omega,h.known _ (by omega),v]
  refine ⟨h₀,h₁,h₂,h₃,?_⟩
  rw [Carrier.advance,Transit.Wake.start,h₁,h₂,h₃]
  simp [localRule,Bool.xor_comm]

theorem flip (h : Holds x width (word c d e)) :
    Holds (ray x 12) width (word c d (!e)) := by
  have r := tick (tick h)
  rw [←Carrier.add,Bool.not_not,show ((e ^^ d) ^^ !d)= !e by cases d <;> cases e <;> decide] at r
  exact r

theorem lap (h : Holds x width (word c d e)) (k : Nat) :
    Holds (ray x (24*k)) width (word c d e) := by
  induction k with
  | zero => rw [Nat.mul_zero,Transit.Wake.start];exact h
  | succ k ih =>
    rw [Nat.mul_succ,show 24*k+24=24*k+12+12 by omega,Carrier.add,Carrier.add]
    have g := flip (flip ih)
    rwa [Bool.not_not] at g

end Bank
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
