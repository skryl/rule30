import Rule30.QuickLibrarySteerPicketRimRelay

namespace Rule30.Quick.Seven.Library.Steer.Picket.Rim
open Vault Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! The only candidate left by the rigidity theorem is the full
stock. Sensitivity there is equivalent to unbounded propagation
from a first discrepant pin. Every fixed distance requires only
a finite search. -/

def crossing (k : Nat) := ∃x : Row, Prefix x (7*k+2) ∧ x (7*k+2)=false ∧ ∃n,trip x n

def testable (k : Nat) := ∃x : Row, Prefix x (7*k+2) ∧ x (7*k+2)=false ∧
    (∀j : Int,71820*k+3≤j → x j=false) ∧ ∃n,8*k≤n ∧ n≤17955*k ∧ trip x n

variable {x : Row} {n : Nat}

theorem reach (k : Nat) (h : Prefix x (7*k+2)) (a : trip x n) :
    ∃m≤n,Prefix (run x (4*m)) (7*k+2) ∧ run x (4*m) (7*k+2)=false := by
  induction k generalizing x n with
  | zero =>
    have p : Head x := h
    exact ⟨n,Nat.le_refl _,p.returns a.1,a.2⟩
  | succ k ih =>
    obtain ⟨m,b,l,_⟩ := gap (fun i d => h i (by omega)) a
    have y : Prefix (up x) (7*k+2) := (lift _ _).mpr (fun i d => h i (by omega))
    obtain ⟨v,d,e,q⟩ := ih y b
    rw [commute] at e q
    rw [up] at q
    rw [lift] at e
    refine ⟨v,by omega,?_⟩
    rw [show 7*↑(k+1:Nat)+2=(7*(k:Int)+2)+7 by omega]
    exact ⟨e,q⟩

theorem finite_iff (k : Nat) : crossing k ↔ testable k := by
  constructor
  · rintro ⟨x,h,p,n,a⟩
    obtain ⟨l,r⟩ := chain k h p a
    let y : Row := fun i => if i<71820*k+3 then x i else false
    have e : ∀i<(71820*(k:Int)+3),x i=y i := by
      intro i q
      simp only [y,if_pos q]
    refine ⟨y,?_,?_,?_,n,l,r,?_,?_⟩
    · intro i d
      rw [←e _ (by omega),h i d]
    · rw [←e _ (by omega),p]
    · intro i d
      simp only [y,if_neg (by omega : ¬i<71820*k+3)]
    · intro i d
      rw [←agree e _ _ (by omega),a.1 i d]
    rw [←agree e _ _ (by omega),a.2]
  rintro ⟨x,h,p,_,n,_,_,a⟩
  exact ⟨x,h,p,n,a⟩

theorem stock_iff : poised stock ↔ ∀k,testable k := by
  constructor
  · intro u k
    obtain ⟨x,e,n,a⟩ := u (7*k+2)
    obtain ⟨m,l,h,p⟩ := reach k (fun i d => (e i d).symm) a
    exact (finite_iff k).mp ⟨_,h,p,n-m,after a l⟩
  intro p j
  obtain ⟨x,h,_,n,a⟩ := (finite_iff _).mpr (p j.toNat)
  exact ⟨x,fun i d => (h i (by omega)).symm,n,a⟩

theorem criterion : (∃x, Head x ∧ silent x ∧ poised x) ↔ ∀k,testable k := by
  rw [←stock_iff]
  constructor
  · rintro ⟨x,h,s,p⟩
    rw [←unique h s p]
    exact p
  intro p
  refine ⟨stock,fun i _ => rfl,?_,p⟩
  intro n
  have q : run stock (4*n)=stock := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.mul_succ,run_add,ih,cycle]
  rw [q];rfl

end Rule30.Quick.Seven.Library.Steer.Picket.Rim
