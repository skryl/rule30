import Rule30.CouplerStripeBankDegreeTable

/-! On one orbit, every block of consecutive four-tick samples contains each assignment. The selectors are determined by clock phase alone. -/
namespace Rule30.WriteChain.Bank.Degree
open Carrier (Agree ray)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (slot record)
open Plan.Packed (ones ones_bit)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

theorem pin (t i : Nat) (w : Word) :
    delta t i 0 1 w=ray seed (phase t i w) (↑(tap i)-2) := by
  obtain ⟨x,h⟩ := Shield.possible t i w true
  exact (write h (Nat.le_refl _)).2.1.symm.trans (h.1 _ (by omega))

theorem equalPhase {t s : Nat} (e : t%4=s%4) (i : Nat) :
    delta t i 0 1=delta s i 0 1 := by
  funext w
  rw [pin,pin]
  have c := (Relay.congruent t i w).trans (e.trans (Relay.congruent s i w).symm)
  exact Relay.same c (enough t i w) (enough s i w)
    (fun j l => (loaded t i w j l).trans (loaded s i w j l).symm) _ (by omega)

variable {x : Row} {t m : Nat} {w : Word} {q : Bool}

theorem turn (h : installed x t m w q) (i : Nat) (l : i≤m) (u : Nat) :
    ray x (t+u+span i) (tap i)=(!ray x (t+u) (tap i)) ∧
      Agree (↑(tap i)-1) (ray x (t+u+span i)) (ray x (t+u)) := by
  have d : installed x (t+u) m (record x (t+u)) (ray x (t+u) (tap m)) := renewed h _
  rcases Nat.eq_or_lt_of_le l with rfl|v
  · exact ⟨by simpa only [Strip.Head.Train.Compare.Order.Bridge.Bank.get,Nat.zero_add,Nat.add_zero] using flips d 0,unchanged d 0⟩
  obtain ⟨y,g,p⟩ := Projection.samePrefix d v
  have a := p.after (span i)
  rw [←Carrier.add,←Carrier.add] at a
  have z : ray y (t+u+span i) (tap i)=(!ray y (t+u) (tap i)) := by
    simpa only [Strip.Head.Train.Compare.Order.Bridge.Bank.get,Nat.zero_add,Nat.add_zero] using flips g 0
  refine ⟨(a _ (by omega)).trans (z.trans (congrArg Bool.not (p _ (by omega)).symm)),?_⟩
  intro j b
  exact (a _ (by omega)).trans (((unchanged g 0) j b).trans (p _ (by omega)).symm)

theorem sweep (h : installed x t m w q) (u : Nat) (z : Word)
    (n : Nat) (l : n≤m+1) :
    ∃k : Nat,k<2^n ∧ ∀i : Nat,i<n → ray x (t+u+4*k) (tap i)=z i := by
  induction n with
  | zero => exact ⟨0,by decide,fun i a => by omega⟩
  | succ n ih =>
    obtain ⟨k,b,f⟩ := ih (by omega)
    rw [Nat.pow_succ]
    by_cases e : ray x (t+u+4*k) (tap n)=z n
    · refine ⟨k,by omega,?_⟩
      intro j a
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a) with rfl|c
      · exact e
      exact f _ c
    have d := turn h n (by omega) (u+4*k)
    rw [←Nat.add_assoc] at d
    refine ⟨k+2^n,by omega,?_⟩
    intro j a
    rw [Nat.mul_add,←Nat.add_assoc,←span]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a) with rfl|c
    · exact d.1.trans ((show ∀a b : Bool,a≠b → (!a)=b by decide) _ _ e)
    have v : tap j<tap n := taller defect c
    exact (d.2 _ (by omega)).trans (f _ c)

end Rule30.WriteChain.Bank.Degree
