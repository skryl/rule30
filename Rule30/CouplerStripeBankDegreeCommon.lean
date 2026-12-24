import Rule30.CouplerStripeBankDegreePair

/-! One of four phases works at arbitrarily high ranks of the same growing clock. Once active at a rank it keeps working on every return to this phase. -/
namespace Rule30.WriteChain.Bank.Degree
open Carrier (Agree ray)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (slot record)
open Plan.Packed (ones ones_bit)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {x : Row} {n d : Nat}

def atPhase (x : Row) (n d : Nat) :=
  let s := ready x (n+1)+d
  Cycle x n s (actual x s n)

theorem pigeon (r : Nat → Nat → Prop) (p : Nat)
    (e : ∀n : Nat,∃d : Nat,d<p ∧ r n d) :
    ∃d : Nat,d<p ∧ ∀m : Nat,∃n : Nat,m≤n ∧ r n d := by
  induction p generalizing r with
  | zero =>
    obtain ⟨_,a,_⟩ := e 0
    omega
  | succ p ih =>
    by_cases g : ∀m : Nat,∃n : Nat,m≤n ∧ r n p
    · exact ⟨p,by omega,g⟩
    obtain ⟨m,b⟩ := Classical.not_forall.mp g
    have a (i : Nat) : ∃d : Nat,d<p ∧ r (m+i) d := by
      obtain ⟨d,h,l⟩ := e (m+i)
      have c : d≠p := fun z => b ⟨m+i,by omega,z ▸ l⟩
      exact ⟨d,by omega,l⟩
    obtain ⟨d,l,f⟩ := ih (fun i j => r (m+i) j) a
    refine ⟨d,by omega,?_⟩
    intro k
    obtain ⟨i,u,v⟩ := f k
    exact ⟨m+i,by omega,v⟩

def common (x : Row) (d : Nat) :=
  ∀m : Nat,∃n : Nat,m≤n ∧ atPhase x n d

theorem unbounded (h : splitAtOne x) : ∃d : Nat,d<4 ∧ common x d :=
  pigeon (atPhase x) 4 (everyRank h)

theorem remainder (x : Row) (n d : Nat) :
    (ready x (n+1)+d)%4=d%4 := by
  rw [ready,span,←Nat.mul_assoc,Nat.mul_comm _ 4,Nat.mul_assoc]
  omega

theorem atPhase.fires (e : atPhase x n d) {t : Nat}
    (v : ready x (n+1)+d≤t) (a : t%4=d%4) :
    contact x n t (actual x (ready x (n+1)+d) n) := by
  have r := remainder x n d
  have g : t=ready x (n+1)+d+4*((t-(ready x (n+1)+d))/4) := by omega
  rw [g]
  exact Cycle.action e _

theorem shared (h : splitAtOne x) :
    ∃d : Nat,d<4 ∧ ∀m : Nat,∃n : Nat,m<n ∧ atPhase x n d ∧
      ∀u : Nat,∃k : Nat,n+u<k ∧ atPhase x k d ∧
        ∀t : Nat,ready x (k+1)+d≤t → t%4=d%4 →
          contact x n t (actual x (ready x (n+1)+d) n) ∧
          contact x k t (actual x (ready x (k+1)+d) k) := by
  obtain ⟨d,l,e⟩ := unbounded h
  refine ⟨d,l,?_⟩
  intro m
  obtain ⟨n,v,a⟩ := e (m+1)
  refine ⟨n,v,a,?_⟩
  intro u
  obtain ⟨k,w,b⟩ := e (n+u+1)
  refine ⟨k,w,b,?_⟩
  intro t z c
  have f : ready x (n+1)≤ready x (k+1) := settled h (by omega)
  exact ⟨a.fires (by omega) c,b.fires z c⟩

end Rule30.WriteChain.Bank.Degree
