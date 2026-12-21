import Rule30.ComplexityGapOdd
import Rule30.Cascade

/-! Two permanent zero columns at odd distance constrain the entire
half-line on their western side. The preperiod plus period of that
half-line is at most 2^k for distance 2k+1. The row need not have
periodic backgrounds. -/
namespace Rule30.Complexity.Gap.Odd
open Carrier Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 1600000

def key (x : Row) (j : Int) (s k : Nat) :=
  pack (fun i => cell x j 1 (s+i)) k

variable {x y : Row} {j : Int} {s t k : Nat}

theorem key_eq (h : key x j s k=key y j t k) : same x y j j s t k := by
  intro i l
  have g := congrArg (fun n => n.testBit i) h
  simpa [key,pack_bit,l] using g

theorem west (a : low x j) (b : low y j)
    (c : low x (j-↑(2*k+1:Nat))) (d : low y (j-↑(2*k+1:Nat)))
    (m : key x j s k=key y j t k) : Agree j (ray x s) (ray y t) := by
  intro i l
  have h := reconstruct a b (determined a b c d (key_eq m)) (j-i).toNat 0
  rw [cell,cell,show j-↑(j-i).toNat=i by omega,Nat.add_zero,Nat.add_zero] at h
  exact h

theorem periodic (a : low x j) (c : low x (j-↑(2*k+1:Nat))) :
    ∃s p : Nat,0<p ∧ s+p≤2^k ∧ ∀i,Agree j (ray x (s+i)) (ray x (s+p+i)) := by
  obtain ⟨s,t,h,l,e⟩ := Cascade.duplicate (2^k) (fun s => key x j s k)
    (fun _ => pack_lt _ _)
  refine ⟨s,t-s,by omega,by omega,?_⟩
  intro i
  rw [show s+(t-s)=t by omega,add,add x t]
  exact (west a a c c e).after i

theorem eventual (n : Nat) (a : ∀t,n≤t → ray x t j=false)
    (c : ∀t,n≤t → ray x t (j-↑(2*k+1:Nat))=false) :
    ∃s p : Nat,n≤s ∧ 0<p ∧ s+p≤n+2^k ∧
      ∀i,Agree j (ray x (s+i)) (ray x (s+p+i)) := by
  have u : low (ray x n) j := by intro t;rw [←add];exact a _ (by omega)
  have v : low (ray x n) (j-↑(2*k+1:Nat)) := by intro t;rw [←add];exact c _ (by omega)
  obtain ⟨s,p,h,l,e⟩ := periodic u v
  refine ⟨n+s,p,by omega,h,by omega,?_⟩
  intro i
  have r := e i
  rwa [←add,←add,←Nat.add_assoc,←Nat.add_assoc,←Nat.add_assoc] at r

end Rule30.Complexity.Gap.Odd
