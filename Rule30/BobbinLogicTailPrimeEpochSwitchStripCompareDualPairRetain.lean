import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareDualPairMemory

/-! The six independent inputs occupy six fixed sites once the counts
are chosen. At every tick the whole row retains both unbounded counts
and all six bits jointly. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race.Dual.Pair

def pin (s : Bool) (a : Nat) (i : Int) :=
  i=site (tick s a)-3 ∨ i=site (tick s a)-4 ∨ i=site (tick s a)-5

theorem onlyPins (a b : Nat) (p e r q f u v w z j k m : Bool) (i : Int)
    (h : ¬pin false a i) (g : ¬pin true b i) :
    input a b p e r q f u i=input a b v w z j k m i := by
  unfold pin at h g
  unfold input install
  simp only [if_neg (show i≠site (tick true b)-3 by omega),
    if_neg (show i≠site (tick true b)-4 by omega),
    if_neg (show i≠site (tick true b)-5 by omega),
    if_neg (show i≠site (tick false a)-3 by omega),
    if_neg (show i≠site (tick false a)-4 by omega),
    if_neg (show i≠site (tick false a)-5 by omega)]

private theorem absent (i : Int) (l : i< -10) : base i=false := by
  rw [base,header,if_pos (by omega)]
  exact (westEdge (literal false) 0).2 _ (by omega)

theorem addressA (a b k : Nat) (p e r q f u : Bool) :
    input a b p e r q f u (site (tick false k))=decide (k=a) := by
  by_cases g : k=a
  · subst k
    rw [decide_eq_true rfl]
    exact congrArg Prod.fst (aRecord _ _ _ _ _ _ _ _)
  rw [input,out _ _ _ _ _ _ _ (by simp [site,tick];omega),
    out _ _ _ _ _ _ _ (by simp [site,tick];omega),
    absent _ (by simp [site,tick];omega),decide_eq_false g]

theorem addressB (a b k : Nat) (p e r q f u : Bool) :
    input a b p e r q f u (site (tick true k))=decide (k=b) := by
  by_cases g : k=b
  · subst k
    rw [decide_eq_true rfl]
    exact congrArg Prod.fst (bRecord _ _ _ _ _ _ _ _)
  rw [input,out _ _ _ _ _ _ _ (by simp [site,tick];omega),
    out _ _ _ _ _ _ _ (by simp [site,tick];omega),
    absent _ (by simp [site,tick];omega),decide_eq_false g]

theorem retained {a b c d : Nat} {p e r q f u v w z j k m : Bool} {t : Nat}
    (h : Rule30.run (input a b p e r q f u) t=Rule30.run (input c d v w z j k m) t) :
    a=c ∧ b=d ∧ p=v ∧ e=w ∧ r=z ∧ q=j ∧ f=k ∧ u=m := by
  have eq : input a b p e r q f u=input c d v w z j k m := by
    apply Classical.byContradiction
    intro neq
    refine run_ne_of_bounded (r:=0) neq ?_ t h
    intro i l
    rw [finite _ _ _ _ _ _ _ _ _ (Or.inr (by omega)),
      finite _ _ _ _ _ _ _ _ _ (Or.inr (by omega))]
  have left := congrFun eq (site (tick false a))
  have right := congrFun eq (site (tick true b))
  rw [addressA,addressA,decide_eq_true rfl] at left
  rw [addressB,addressB,decide_eq_true rfl] at right
  have l := of_decide_eq_true left.symm
  have g := of_decide_eq_true right.symm
  subst c
  subst d
  exact ⟨rfl,rfl,recover (congrArg (fun x => samples x a b) eq)⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race.Dual.Pair
