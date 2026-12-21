import Rule30.BobbinLogicTailPrimeEpochForkDigits

/-!
A short certificate identifies the first two persistent digits,
including which of two possible locations is digit 1. Proof uses
the first return on the lower rays and failure to return on the
selected ray after one further complete period.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
open Rule30.Carrier (ray Agree)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000


open Rule30.Transit.Wake (Rail Closed resolve)
open Registers
variable {x : Row} {n w j p : Nat} {a b c d : Bool}

def Cert (n w j p : Nat) :=
  let f := motion (exactBand n w) p
  let g := motion (exactBand n w) (p+p)
  j<n ∧ f.mask%2^j=2^j-1 ∧ f.bits%2^j=w%2^j ∧
  f.mask.testBit j=true ∧ g.mask.testBit j=true ∧ g.bits.testBit j≠f.bits.testBit j

theorem Holds.certify (h : Holds x n w) (u : 3∣p) (l : 0<p) (f : Cert n w j p) :
    Rail x p (↑j) := by
  obtain ⟨r,e,g,a,b,c⟩ := f
  have hx := h.trim (Nat.le_of_lt r) rfl
  have hy := h.later u (show Covers (motion (exactBand n w) p) j (w%2^j) from ⟨e,g⟩)
  have lo : Closed x p ((j:Int)-1) := by
    intro i m
    by_cases k : i<0
    · exact (hy.west i (by omega)).trans (hx.west _ (by omega)).symm
    rw [show i=(↑i.toNat:Int) by omega,hy.known _ (by omega),hx.known _ (by omega)]
  apply resolve lo l
  intro bad
  have q := bad _ (Int.le_refl _)
  rw [←Carrier.add,(h.initial.go _).known j b,(h.initial.go _).known j a] at q
  exact c q

theorem seed (h : Holds x 66 (control c)) : Seed x 0 := by
  constructor
  · rw [Transit.Wake.start]
    intro j l
    by_cases q : j=0
    · subst j
      have z := h.known 0 (by decide)
      exact z.trans (by cases c <;> decide)
    exact h.west _ (by omega)
  rw [Transit.Wake.start]
  have z := h.known 1 (by decide)
  exact fun g => (show (control c).testBit 1≠stock 1 by cases c <;> decide) (z.symm.trans g)

theorem supplied (h : Holds x 122 (program c a b)) : Holds x 66 (control c) :=
  h.trim (by decide) (by cases c <;> cases a <;> cases b <;> decide)

private theorem proofs : ∀ c d : Bool,
    Cert 122 (state c d) 9 3 ∧ Cert 122 (state c d) (address c) 6 := by
  unfold Cert
  decide +kernel

theorem first (h : Holds x 122 (state c d)) :
    Rail x 3 9 ∧ Rail x 6 (↑(address c)) :=
  ⟨h.certify (j:=9) (by decide) (by decide) (proofs c d).1,
    h.certify (by decide) (by decide) (proofs c d).2⟩

theorem slots (h : Holds x 66 (control c)) :
    slot x 0=9 ∧ slot x 1=↑(address c) := by
  obtain ⟨_,q⟩ := settles h
  obtain ⟨f,g⟩ := first q
  exact ⟨((seed h).index (i:=0) f).symm,((seed h).index (i:=1) g).symm⟩

theorem growing (h : Holds x 66 (control c)) (m firstTime : Nat) (w : Arithmetic.Tape) :
    slot x 0=9 ∧ slot x 1=↑(address c) ∧
    (∀i,slot x i<slot x (i+1)) ∧
    ∃ q, firstTime≤q ∧ ∀ k i, i<m →
      ray x (3*(q+2^m*k)) (slot x i)=w i :=
  ⟨(slots h).1,(slots h).2,(seed h).next,(seed h).wide m firstTime w⟩
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
