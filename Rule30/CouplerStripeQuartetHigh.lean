import Rule30.CouplerStripeQuartetController

/-! Repeated highs erase uncontrolled suffixes. The first five
columns can be handled directly by the local equation. -/
namespace Rule30.WriteChain.Quartet
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

def Often (x : Row) (s : Nat) (j : Int) (P : Nat) :=
  ∀u,s≤u → ∃t,u≤t ∧ t≤u+2*P+19 ∧ ray x t j=true

variable {x : Row} {j k : Int} {s t P : Nat}

theorem Often.ofLow (h : ∀u,s≤u →
    (∀t,u≤t → t≤u+2*P+19 → ray x t j=false) → False) : Often x s j P := by
  intro u l
  apply Classical.byContradiction
  intro bad
  apply h u l
  intro i a b
  cases e : ray x i j
  · rfl
  exact False.elim (bad ⟨i,a,b,e⟩)

theorem Source.bit (h : Source x s k P) (u : Nat) (l : s≤u) (b : Bool) :
    ∃t,u≤t ∧ t≤u+P ∧ ray x t k=b := by
  by_cases e : ray x u k=b
  · exact ⟨u,by omega,by omega,e⟩
  exact ⟨u+P,by omega,by omega,(h.flips u l).trans
    ((show ∀a b : Bool,a≠b → (!a)=b by decide) _ _ e)⟩

theorem Source.second (h : Source x s k P) : Often x s (k+2) P := by
  intro u l
  obtain ⟨t,a,b,e⟩ := h.bit u l false
  exact ⟨t+1,by omega,by omega,by rw [h.read (by omega),e];rfl⟩

theorem Source.third (h : Source x s k P) : Often x s (k+3) P := by
  apply Often.ofLow
  intro u l z
  obtain ⟨t,a,b,e⟩ := h.bit u l true
  have c := z (t+1+1) (by omega) (by omega)
  rw [Carrier.advance,show k+3-2=k+1 by omega,show k+3-1=k+2 by omega,
    h.stays (by omega),h.read (by omega),e,z (t+1) (by omega) (by omega)] at c
  contradiction

theorem beforeLow (h : ray x t j=false) (a : ray x (t+1) j=false) :
    ray x t (j-2)=ray x t (j-1) := by
  rw [Carrier.advance,h] at a
  exact (show ∀u v : Bool,localRule u v false=false → u=v by decide) _ _ a

theorem Source.matching (h : Source x s k P) (z : P%6=2 ∨ P%6=4) (u : Nat) (l : s≤u) :
    ∃t,u≤t ∧ t≤u+P ∧ ray x t k=ray x (t+1) k := by
  apply Classical.byContradiction
  intro bad
  have e (t : Nat) (a : u≤t) (b : t≤u+P) : ray x (t+1) k=(!ray x t k) :=
    (show ∀r w : Bool,r≠w → w=(!r) by decide) _ _ (fun g => bad ⟨t,a,b,g⟩)
  have g (n : Nat) (p : 2*n≤P) : ray x (u+2*n) k=ray x u k := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show u+2*(n+1)=u+2*n+1+1 by omega,e _ (by omega) (by omega),
        e _ (by omega) (by omega),Bool.not_not,ih (by omega)]
  have d := g (P/2) (by omega)
  rw [show 2*(P/2)=P by omega,h.flips u l] at d
  exact (show ∀b : Bool,(!b)≠b by decide) _ d

end Rule30.WriteChain.Quartet
