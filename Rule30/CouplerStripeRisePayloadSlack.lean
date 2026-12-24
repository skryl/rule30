import Rule30.CouplerStripeRisePayloadLift

/-! As long as each new marker advances by exactly two cells,
a nonzero temporal difference stays alive. Its order approaches the
new return period by one each time. This bounds the number of such
advances without bounding how far the next jump can be. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Payload
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

abbrev seed := Depth.base true

variable {i j : Int} {m : Nat}

theorem high (j : Int) (l : j≤0) : ∃t,right seed t j=true := by
  have aux : ∀n : Nat,∃t,right seed t (-↑n)=true := by
    intro n
    induction n with
    | zero =>
      exact ⟨0,by rw [Switch.Register.start];exact (Flow.startEdge true).1⟩
    | succ n ih =>
      obtain ⟨t,e⟩ := ih
      by_cases d : right seed t (-↑(n+1:Nat))=true
      · exact ⟨_,d⟩
      exact ⟨t+1,by
        rw [Switch.Register.advance,show -↑(n+1:Nat)+1=-↑n by omega,e]
        simp at d
        simp [d]⟩
  have y := aux (-j).toNat
  rwa [show -↑(-j).toNat=j by omega] at y

theorem changing (p : Rank m i) :
    ∃t,delta (col seed (i+1)) 1 t=true := by
  obtain ⟨t,e⟩ := high (i+2) (by have := p.depth;omega)
  refine ⟨t,?_⟩
  change (right seed (t+1) (i+1) ^^ right seed t (i+1))=true
  rw [Switch.Register.advance,show i+1+1=i+2 by omega,e]
  simp

def Margin (m : Nat) (i : Int) (b : Nat) :=
  ∃n t,0<n ∧ delta (col seed (i+1)) n t=true ∧ Rise.pulse m=n+b

theorem first (p : Rank m i) : Margin m i (Rise.pulse m-1) := by
  obtain ⟨t,e⟩ := changing p
  exact ⟨1,t,by decide,e,by have := limit p 1 t e;omega⟩

theorem less (p : Rank m i) {b : Nat} (h : Margin m i b) : 0<b := by
  obtain ⟨n,t,l,d,e⟩ := h
  have y := limit p n t d
  omega

theorem shrinks (p : Rank m i) {b : Nat} (h : Margin m i b) :
    Margin (m+1) (i-2) (b-1) := by
  have z := less p h
  obtain ⟨n,t,l,d,e⟩ := h
  refine ⟨Rise.pulse m+1+n,t,by omega,?_,by rw [Rise.twice];omega⟩
  rwa [show i-2+1=i-1 by omega,transfer (opposite p) (eastern p) (period m) n l]

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Payload
