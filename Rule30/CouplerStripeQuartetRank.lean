import Rule30.CouplerStripeQuartetPeriod

/-! The program period is forced by the tap. Any two such
controllers have disjoint ten-cell states, even if their transient
delays differ. -/
namespace Rule30.WriteChain.Quartet
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

variable {x : Row} {s t P : Nat} {k : Int}

theorem Source.least (h : Source x s k P) (n : Nat) (r : P=2^n)
    (d a : Nat) (e : ∀u,a≤u → word x k (u+d)=word x k u) : 2*P ∣ d := by
  let v := a+s
  have same (m : Nat) : ray x (v+d*m) k=ray x v k := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,←ih]
      apply recover
      intro j _
      rw [show v+d*m+d+j=v+d*m+j+d by omega,e _ (by unfold v;omega)]
  apply Classical.byContradiction
  intro bad
  rw [r,Nat.mul_comm,←Nat.pow_succ] at bad
  obtain ⟨j,m,f⟩ := multiple n d bad
  have g := same j
  rw [f,←r,h.alternate (by unfold v;omega)] at g
  exact (show ∀a : Bool,(!a)≠a by decide) _ g

theorem Source.spacing {l : Int} {R : Nat}
    (h : Source x s k P) (z : P%6=2 ∨ P%6=4) (g : Source x t l R)
    (a : k<l) : k+10≤l := by
  let u := s+t
  have f : k<l-1 := by
    obtain ⟨j,b,_,p⟩ := h.bit u (by unfold u;omega) true
    by_cases e : k=l-1
    · rw [e,g.zero j (by unfold u at *;omega)] at p
      contradiction
    omega
  apply Int.le_of_not_gt
  intro bad
  obtain ⟨j,b,_,p⟩ := h.lit z (l-1) f (by omega) u (by unfold u;omega)
  rw [g.zero j (by unfold u at *;omega)] at p
  contradiction

theorem start (a : ∀u,s≤u → ray x u (k-1)=false)
    (b : ∀u,s≤u → ray x (u+P) k=(!ray x u k)) :
    Source x (s+P+1) k P := by
  obtain ⟨v,l,g,y⟩ : ∃v,s≤v ∧ v≤s+P ∧ ray x v k=true := by
    by_cases e : ray x s k=true
    · exact ⟨s,by omega,by omega,e⟩
    exact ⟨s+P,by omega,by omega,by
      have eq : ray x s k=false := (show ∀a : Bool,a≠true → a=false by decide) _ e
      rw [b s (by omega),eq];rfl⟩
  have z : Source x (v+1) k P := by
    refine ⟨fun u c => a u (by omega),fun u c => b u (by omega),?_⟩
    rw [Carrier.advance,show k+1-2=k-1 by omega,a _ l,Int.add_sub_cancel,y]
    simp [localRule]
  exact z.later (by omega)

end Rule30.WriteChain.Quartet
