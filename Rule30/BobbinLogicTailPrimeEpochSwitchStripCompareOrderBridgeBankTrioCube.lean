import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankTrioTruth

/-! Eight consecutive samples cover all three-bit assignments.
The entire earlier prefix agrees at every sample. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Trio
open Carrier (Agree ray)

variable {x : Row} {s i j k p u : Nat}

private theorem setBit (a : Active x u i p) (b : Bool) :
    ∃m : Nat,m≤1 ∧ bit x i (u+p*m)=b ∧ Agree (↑i-1) (ray x (u+p*m)) (ray x u) := by
  by_cases d : bit x i u=b
  · exact ⟨0,by decide,d,fun _ _ => rfl⟩
  refine ⟨1,by decide,?_,?_⟩
  · rw [Nat.mul_one]
    exact a.flip.trans ((show ∀r t : Bool,r≠t → (!r)=t by decide) _ _ d)
  rw [Nat.mul_one]
  exact a.lower

theorem cube (h : Window x s i j k p) (l : s≤u) (a b c : Bool) :
    ∃m : Nat,m<8 ∧ bit x i (u+p*m)=a ∧ bit x j (u+p*m)=b ∧ bit x k (u+p*m)=c := by
  obtain ⟨v,f,d,_⟩ := setBit (h.low u l) a
  obtain ⟨w,g,e,y⟩ := setBit (h.mid (u+p*v) (by omega)) b
  obtain ⟨z,o,r,t⟩ := setBit (h.high (u+p*v+(p+p)*w) (by omega)) c
  have a1 := h.first
  have a2 := h.second
  refine ⟨v+2*w+4*z,by omega,?_⟩
  rw [show u+p*(v+2*w+4*z)=u+p*v+(p+p)*w+((p+p)+(p+p))*z by
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc p 2,←Nat.mul_assoc p 4,Nat.mul_two,
      show p*4=p+p+(p+p) by omega]
    omega]
  exact ⟨(t _ (by omega)).trans ((y _ (by omega)).trans d),(t _ (by omega)).trans e,r⟩

theorem intact (h : Window x s i j k p) (l : s≤u) (m : Nat) :
    Agree (↑i-1) (ray x (u+p*m)) (ray x u) := by
  induction m with
  | zero => exact fun _ _ => rfl
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact fun y g => ((h.low (u+p*m) (by omega)).lower _ g).trans (ih _ g)

def output (x : Row) (i j k : Nat) (q r sign : Bool) (u : Nat) :=
  ray x u (↑k-1)=false ∧
    table x i j k q r sign u ∧
    bit x k (u+1)=(bit x k u ^^ test q r sign (bit x i u) (bit x j u))

structure Block (x : Row) (s i j k p : Nat) (q r sign : Bool) : Prop where
  fixed : ∀m : Nat,Agree (↑i-1) (ray x (s+p*m)) (ray x s)
  write : ∀m : Nat,output x i j k q r sign (s+p*m)
  all : ∀n : Nat,∀a b c : Bool,∃m : Nat,n≤m ∧ m<n+8 ∧
    bit x i (s+p*m)=a ∧ bit x j (s+p*m)=b ∧ bit x k (s+p*m)=c

theorem identified (a : Window x s i j k p) {v : Nat} (g : s≤v)
    (z : parity (pulse x k) v p=true) : ∃q r sign : Bool,Block x v i j k p q r sign := by
  obtain ⟨q,r,b,f⟩ := permanent a g z
  refine ⟨q,r,b,intact a g,?_,?_⟩
  · intro m
    have h := a.high (v+p*m) (by omega)
    refine ⟨h.zero,f m,?_⟩
    exact h.write.trans (congrArg (fun z => bit x k (v+p*m) ^^ z) (f m))
  intro n d e h
  obtain ⟨m,rng,w⟩ := cube a (u:=v+p*n) (by omega) d e h
  refine ⟨n+m,by omega,by omega,?_⟩
  rw [Nat.mul_add,←Nat.add_assoc]
  exact w

theorem make (a : Window x s i j k p) (l : s≤u) :
    ∃v : Nat,u≤v ∧ v<u+p ∧ ∃q r sign : Bool,Block x v i j k p q r sign := by
  obtain ⟨v,lo,hi,z⟩ := witness a l
  exact ⟨v,lo,hi,identified a (Nat.le_trans l lo) z⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Trio
