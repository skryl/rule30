import Rule30.CouplerStripeSelectBankPath

/-! Within each full period D changes in both directions.
C also rises with D retained high. These are three distinct
commands to the next cell, issued entirely by the automaton. -/
namespace Rule30.WriteChain.Select.Bank
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Quartet (Engine)

def Dynamic (x : Row) (j : Int) (P a : Nat) :=
  (∀t,a≤t → ∃u,t≤u ∧ u≤t+1 ∧ Visit x j u (address x j u) (memory x j u).2) ∧
    ∀b d : Bool,(b=true → d=true) → ∀t,a≤t → ∃u,t≤u ∧ u<t+2*P ∧ Visit x j u b d

variable {x : Row} {s P t : Nat} {j : Int}

theorem cycle (h : Engine x s j P) (l : s+8*(2*P+20)≤t) :
    memory x j (t+2*P)=memory x j t := by
  have e (u : Nat) : ray x (s+u) j=ray x (s+2*P+u) j := by
    rw [show s+2*P+u=s+u+P+P by omega,h.source.flips _ (by omega),
      h.source.flips _ (by omega),Bool.not_not]
  have d (i : Nat) (a : i≤9) : ray x (t+1) (j+↑i)=ray x (t+2*P+1) (j+↑i) := by
    have u := h.source.sync (h.source.later (t:=s+2*P) (by omega))
      h.residue e i a (t+1-s) (by omega)
    rwa [show s+(t+1-s)=t+1 by omega,
      show s+2*P+(t+1-s)=t+2*P+1 by omega] at u
  exact Prod.ext (d 3 (by decide)).symm (d 4 (by decide)).symm

theorem often (h : Engine x s j P) (a : s+8*(2*P+20)≤t) (n : Fin 3) :
    ∃u,t≤u ∧ u<t+2*P ∧ Visit x j u (want n).1 (want n).2 := by
  let z := fun k => memory x j (t+k)
  let b := fun k => address x j (t+k)
  have r := h.residue
  have e (k : Nat) : z (k+1)=step (z k) (b k) := by
    unfold z b
    rw [←Nat.add_assoc,update h.source (by omega)]
  have g (k : Nat) : b (k+P)=(!b k) := by
    unfold b address
    rw [←Nat.add_assoc,h.source.flips _ (by omega)]
  obtain ⟨k,l,v,w⟩ := occurs n z b e P (by omega) (by omega) (cycle h a) g
  exact ⟨t+k,by omega,by omega,attempt h.source (by omega) _ _ ⟨v,w⟩⟩

theorem active (h : Engine x s j P) : Dynamic x j P (s+8*(2*P+20)) := by
  refine ⟨fun t l => rearm h.source (by omega),?_⟩
  intro b d u t l
  cases b <;> cases d
  · exact often h l 0
  · exact often h l 1
  · exact False.elim (Bool.false_ne_true (u rfl))
  exact often h l 2

theorem downstream {a : Nat} (h : Dynamic x j P a) (l : a≤t) :
    let z := fun u => ray x (u+2) (j+5)
    (∃u,t≤u ∧ u<t+2*P ∧ Visit x j u false false ∧ z (u+1)=true) ∧
    (∃u,t≤u ∧ u<t+2*P ∧ Visit x j u false true ∧ z (u+1)=z u) ∧
    (∃u,t≤u ∧ u<t+2*P ∧ Visit x j u true true ∧ z (u+1)=false) := by
  obtain ⟨u,c,d,e⟩ := h.2 false false (by decide) t l
  obtain ⟨v,f,g,r⟩ := h.2 false true (by decide) t l
  obtain ⟨w,i,k,m⟩ := h.2 true true (by decide) t l
  refine ⟨⟨u,c,d,e,?_⟩,⟨v,f,g,r,?_⟩,⟨w,i,k,m,?_⟩⟩
  · simpa using use e
  · simpa using use r
  simpa using use m

end Rule30.WriteChain.Select.Bank
