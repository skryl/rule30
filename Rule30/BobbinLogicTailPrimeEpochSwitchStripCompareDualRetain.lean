import Rule30.Front
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareDualSelect

/-! Only one literal bit changes when either payload changes. Both
records remain distinguishable in the entire row after any number
of ticks. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race.Dual

theorem pins (a b : Nat) (p q u v : Bool) (i : Int)
    (l : i≠site (left a)-3 ∧ i≠site (right b)-3) :
    board a b p q i=board a b u v i := by
  unfold board input put
  simp only [if_neg l.1,if_neg l.2]

theorem leftData (a b : Nat) (p q : Bool) :
    board a b p q (site (left a)-3)=p :=
  congrArg (fun z => z.2.2.2) (leftRecord a b p (!q))

theorem rightData (a b : Nat) (p q : Bool) :
    board a b p q (site (right b)-3)=(!q) :=
  congrArg (fun z => z.2.2.2) (rightRecord a b p (!q))

private theorem empty (i : Int) (l : i< -10) : base i=false := by
  rw [base,header,if_pos (by omega)]
  exact (westEdge (literal false) 0).2 _ (by omega)

theorem addressLeft (a b k : Nat) (p q : Bool) :
    board a b p q (site (left k))=decide (k=a) := by
  by_cases l : k=a
  · subst k
    rw [decide_eq_true rfl]
    exact congrArg Prod.fst (leftRecord a b p (!q))
  rw [board,input,after _ _ _ _ (by unfold site left right;omega),
    after _ _ _ _ (by unfold site left;omega),
    empty _ (by unfold site left;omega),decide_eq_false l]

theorem addressRight (a b k : Nat) (p q : Bool) :
    board a b p q (site (right k))=decide (k=b) := by
  by_cases l : k=b
  · subst k
    rw [decide_eq_true rfl]
    exact congrArg Prod.fst (rightRecord a b p (!q))
  rw [board,input,after _ _ _ _ (by unfold site right;omega),
    after _ _ _ _ (by unfold site left right;omega),
    empty _ (by unfold site right;omega),decide_eq_false l]

theorem retained {a b c d : Nat} {p q u v : Bool} {t : Nat}
    (h : Rule30.run (board a b p q) t=Rule30.run (board c d u v) t) :
    a=c ∧ b=d ∧ p=u ∧ q=v := by
  have g : agrees (board a b p q) (board c d u v) 0 := by
    intro i l
    rw [board,board,tails _ _ _ _ _ (Or.inr (by omega)),
      tails _ _ _ _ _ (Or.inr (by omega))]
  have e : board a b p q=board c d u v := by
    apply Classical.byContradiction
    intro neq
    exact run_ne_of_bounded (r:=0) neq (fun i l => g i (by omega)) t h
  have f := congrFun e (site (left a))
  have k := congrFun e (site (right b))
  rw [addressLeft,addressLeft,decide_eq_true rfl] at f
  rw [addressRight,addressRight,decide_eq_true rfl] at k
  have s := of_decide_eq_true f.symm
  have z := of_decide_eq_true k.symm
  subst c
  subst d
  have m := congrFun e (site (left a)-3)
  have n := congrFun e (site (right b)-3)
  rw [leftData,leftData] at m
  rw [rightData,rightData] at n
  exact ⟨rfl,rfl,m,Bool.not_inj n⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race.Dual
