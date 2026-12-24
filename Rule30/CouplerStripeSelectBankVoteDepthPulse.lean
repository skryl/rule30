import Rule30.CouplerStripeSelectBankVoteDepthRepeat

/-! On one fixed seed even the short scans correct their
polarity. Every second positive start toggles its chosen payload.
The other starts preserve theirs. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Depth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Switch.Register (right)
attribute [local irreducible] Switch.Register.right Carrier.ray

variable {k n : Nat} {a : Bool}

theorem lowShort (g : Gap (epoch true n) k a) : Clear (bit true n) k := by
  by_cases h : odd n=true
  · right
    right
    have z := (near true n).2.2.1
    rw [h] at z
    have v := g.size
    have u := nearSpot k a
    by_cases e : k=2
    · exact e
    rw [g.clear _ (by omega) (by omega)] at z
    contradiction
  right
  left
  rw [bit,show odd n=false from (show ∀b : Bool,b≠true → b=false by decide) _ h]
  rfl

theorem pulse (g : Gap (epoch true n) k a) :
    ray (epoch true n) (k+3) 7=a ∧
    data (done (epoch true n) k a) k=(data (epoch true n) k ^^ bit true n) :=
  ⟨echo g (eastern (ready true n)) (lowShort g),
    corrected (scan g) (eastern (ready true n)) (lowShort g)⟩

theorem allStarts (t : Nat) (l : 0<t) (m : Launch (right (base true) t)) :
    let y := right (base true) t
    ∃n k a,t=4096*(n+1) ∧ k≤t ∧ Scan y (returned true n) k a ∧
      ray y (k+3) 7=a ∧ data (done y k a) k=(data y k ^^ returned true n) := by
  dsimp only
  obtain ⟨n,k,a,e,u,g⟩ := timed true t l m
  refine ⟨n,k,a,e,u,g,?_⟩
  rw [e,returned,(previous true n).1]
  rw [e] at g
  exact pulse (n:=n+1) g.address

theorem alternates (n : Nat) :
    returned true (n+1)=(!returned true n) := by
  rw [returned,returned,(previous true (n+1)).1,(previous true n).1,nextBit]

end Rule30.WriteChain.Select.Bank.Vote.Depth
