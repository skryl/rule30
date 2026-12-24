import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankTrioOdd

/-! An odd four-entry table has exactly one exceptional pair.
The two controls, in physical order, label its four inputs. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Trio

def test (q r sign a b : Bool) := sign ^^ ((a == q) && (b == r))

def table (x : Row) (i j k : Nat) (q r sign : Bool) (u : Nat) :=
  pulse x k u=test q r sign (bit x i u) (bit x j u)

set_option maxHeartbeats 1000000 in
private theorem truth :
    ∀a b c h l m n : Bool,odd h l m n=true → ∃q r sign : Bool,
      h=test q r sign a b ∧ l=test q r sign (!a) c ∧
      m=test q r sign a (!b) ∧ n=test q r sign (!a) (!c) := by decide +kernel

variable {x : Row} {s i j k p u : Nat} {q r sign : Bool}

theorem four (a : Window x s i j k p) (l : s≤u) (z : parity (pulse x k) u p=true) :
    ∃q r sign : Bool,
      table x i j k q r sign u ∧ table x i j k q r sign (u+p) ∧
      table x i j k q r sign (u+(p+p)) ∧ table x i j k q r sign (u+p+(p+p)) := by
  have g := a.first
  have low : bit x i (u+p)=(!bit x i u) := (a.low u l).flip
  have next (v : Nat) (h : s≤v) :
      bit x i (v+(p+p))=bit x i v ∧ bit x j (v+(p+p))=(!bit x j v) :=
    ⟨(a.mid v h).lower _ (by omega),(a.mid v h).flip⟩
  obtain ⟨q,r,b,d,e,f,y⟩ := truth (bit x i u) (bit x j u) (bit x j (u+p)) _ _ _ _ z
  have n := next (u+p) (by omega)
  refine ⟨q,r,b,d,?_,?_,?_⟩
  · rw [table,low]
    exact e
  · rw [table,(next u l).1,(next u l).2]
    exact f
  rw [table,n.1,n.2,low]
  exact y

theorem repeats (a : Window x s i j k p) (l : s≤u) (e : table x i j k q r sign u) :
    table x i j k q r sign (u+cycle p) := by
  rw [table,pulseAgain a l,(lowAgain a l).1,(lowAgain a l).2]
  exact e

theorem permanent (a : Window x s i j k p) (l : s≤u) (z : parity (pulse x k) u p=true) :
    ∃q r sign : Bool,∀m : Nat,table x i j k q r sign (u+p*m) := by
  obtain ⟨q,r,b,d,e,f,y⟩ := four a l z
  refine ⟨q,r,b,?_⟩
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases large : 4≤m
    · have h := repeats a (u:=u+p*(m-4)) (by omega) (ih _ (by omega))
      rwa [show u+p*m=u+p*(m-4)+cycle p by
        have g := congrArg (fun j => p*j) (Nat.sub_add_cancel large)
        simp only [Nat.mul_add,Nat.mul_succ,Nat.mul_zero] at g
        unfold cycle
        omega]
    rcases (show m=0 ∨ m=1 ∨ m=2 ∨ m=3 by omega) with m0|m1|m2|m3
    · rw [m0,Nat.mul_zero,Nat.add_zero];exact d
    · rw [m1,Nat.mul_one];exact e
    · rw [m2,Nat.mul_two];exact f
    rw [m3,show p*3=p+(p+p) by omega,←Nat.add_assoc]
    exact y

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Trio
