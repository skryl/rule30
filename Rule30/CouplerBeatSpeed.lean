import Rule30.CouplerBeatLedger
import Rule30.CouplerBeatVerify

/-! The slow class is forward invariant. Consecutive fast states
advance at least 6/5 per tick up to a bounded endpoint error. -/
namespace Rule30.Coupler.Beat.Wake
open Center.Reverse (word short crop tail)
open Center (word_bit driven)
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option Elab.async false

variable {x y : Row} {a b i j : Int} {p r v n t f : Nat}

def tight : Tree → Bool
  | .leaf v => decide (v<1024 → v≤93)
  | .fork z o => tight z && tight o

theorem small : ∀p : Fin 80,tight (ledger p.val)=true := by decide +kernel

theorem lowBound (z : Tree) (e : tight z=true) (l : value z x i<1024) :
    value z x i≤93 := by
  induction z generalizing i with
  | leaf v =>
    rw [tight,decide_eq_true_eq] at e
    exact e l
  | fork z o u w =>
    rw [tight,Bool.and_eq_true] at e
    rw [value] at *
    by_cases b : x i=true
    · rw [if_pos b] at l ⊢
      exact w e.2 l
    rw [if_neg b] at l ⊢
    exact u e.1 l

def cost (x : Row) (a : Int) (d : Nat → Int) (t : Nat) :=
  grade ledger (run x t) (a+10*(t:Int)) (d t)

variable {d : Nat → Int}

theorem control (h : Path x a d) (t : Nat) :
    Valid (cost x a d t) (cost x a d (t+1)) (d (t+1)-d t) := by
  have e := h (t+1)
  rw [run,show a+10*↑(t+1:Nat)=a+10*(t:Int)+10 by omega] at e
  unfold cost
  rw [run,show a+10*↑(t+1:Nat)=a+10*(t:Int)+10 by omega]
  exact advances checked (h t) e

theorem light (e : cost x a d t<1024) : cost x a d t≤93 :=
  lowBound _ (small ⟨_,phaseBound ..⟩) e

theorem heavy (x : Row) (a : Int) (d : Nat → Int) (t : Nat) : cost x a d t≤1065 :=
  bounded checked _ _ _

theorem trapped (h : Path x a d) (e : cost x a d t<1024) (n : Nat) :
    cost x a d (t+n)<1024 ∧
      (cost x a d (t+n):Int)+5*(d (t+n)-d t)≤cost x a d t+3*(n:Int) := by
  induction n with
  | zero => exact ⟨e,by simp⟩
  | succ n ih =>
    have r := control h (t+n)
    rw [Valid,if_pos ih.1] at r
    rw [←Nat.add_assoc]
    exact ⟨r.1,by omega⟩

theorem slow (h : Path x a d) (e : cost x a d t<1024) (n : Nat) :
    cost x a d (t+n)<1024 ∧ 5*(d (t+n)-d t)≤3*(n:Int)+93 := by
  obtain ⟨u,w⟩ := trapped h e n
  exact ⟨u,by have := light e;omega⟩

theorem rapid (h : Path x a d) (e : 1024≤cost x a d (t+n)) :
    1024≤cost x a d t ∧
      (cost x a d (t+n):Int)+6*(n:Int)≤cost x a d t+5*(d (t+n)-d t) := by
  induction n with
  | zero => exact ⟨e,by simp⟩
  | succ n ih =>
    have r := control h (t+n)
    rw [←Nat.add_assoc] at e ⊢
    rw [Valid] at r
    split at r
    · omega
    have v := ih (by omega)
    exact ⟨v.1,by omega⟩

theorem fast (h : Path x a d) (e : 1024≤cost x a d (t+n)) :
    1024≤cost x a d t ∧ 6*(n:Int)-41≤5*(d (t+n)-d t) := by
  obtain ⟨u,w⟩ := rapid h e
  exact ⟨u,by have := heavy x a d t;omega⟩

theorem alternatives (h : Path x a d) :
    (∃t,∀n,5*(d (t+n)-d t)≤3*(n:Int)+93) ∨
      ∀t n : Nat,6*(n:Int)-41≤5*(d (t+n)-d t) := by
  by_cases z : ∃t,cost x a d t<1024
  · obtain ⟨t,e⟩ := z
    exact Or.inl ⟨t,fun n => (slow h e n).2⟩
  exact Or.inr fun t n => (fast (t:=t) (n:=n) h
    (Nat.le_of_not_gt (fun e => z ⟨_,e⟩))).2

end Rule30.Coupler.Beat.Wake
