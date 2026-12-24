import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareRaceSignal

/-! The complete orbit retains the two inputs and the payload jointly.
This is an injectivity statement, not a local inverse reader. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race

private theorem firstUnique {x y : Row} {i j : Nat} (e : x=y)
    (h : first x i) (g : first y j) : i=j := by
  subst y
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact False.elim (g.2 _ l h.1)
  · exact l
  exact False.elim (h.2 _ l g.1)

private theorem strictA {i j : Nat} (h : i<j) : arrivalA i<arrivalA j :=
  Nat.lt_trans (earlier i i (Nat.le_refl _)) (later j i h)

private theorem strictB {i j : Nat} (h : i<j) : arrivalB i<arrivalB j :=
  Nat.lt_trans (later j i h) (earlier j j (Nat.le_refl _))

private theorem unique {f : Nat → Nat} (h : ∀{i j},i<j → f i<f j)
    {i j : Nat} (e : f i=f j) : i=j := by
  rcases Nat.lt_trichotomy i j with l|l|l
  · have := h l;omega
  · exact l
  have := h l;omega

private theorem remove (x : Row) (t : Nat) (p : Bool) :
    beacon (beacon x t p) t p=x := by
  funext i
  by_cases h : i=site t
  · simp [beacon,h]
  by_cases g : i=site t-1
  · simp only [beacon,if_neg h,if_pos g]
    cases p <;> cases x i <;> rfl
  rw [unchanged _ _ _ _ ⟨h,g⟩,unchanged _ _ _ _ ⟨h,g⟩]

private theorem different {a b d : Nat} (l : b<d) (p q : Bool) :
    input a b p≠input a d q := by
  intro e
  have h := congrFun e (site (arrivalB b))
  have g := strictB l
  rw [input,input,unchanged (prepared a) (arrivalB d) _ _ (by unfold site;omega),
    beacon,if_pos rfl] at h
  generalize prepared a (site (arrivalB b))=z at h
  cases z <;> contradiction

theorem recover {a b c d : Nat} {p q : Bool} (e : input a b p=input c d q) :
    a=c ∧ b=d ∧ p=q := by
  have t := firstUnique e (encounter a b p) (encounter c d q)
  have f := (decision a b p).1
  rw [e,t,(decision c d q).1] at f
  by_cases h : b<a
  · have g : d<c := of_decide_eq_true (f.trans (decide_eq_true h))
    have y := (selection a b p).1
    rw [e,t,(selection c d q).1,if_pos h,if_pos g] at y
    rw [tick,tick,Nat.min_eq_right (Nat.le_of_lt (later _ _ h)),
      Nat.min_eq_right (Nat.le_of_lt (later _ _ g))] at t
    have l := unique strictB t
    subst d
    subst q
    have u := congrArg (fun z => beacon z (arrivalB b) (payload (arrivalB b) p)) e
    change beacon (input a b p) (arrivalB b) _=beacon (input c b p) (arrivalB b) _ at u
    rw [input,input,remove,remove] at u
    exact ⟨unique strictA (firstUnique u (preparedFirst a) (preparedFirst c)),rfl,rfl⟩
  have g : ¬d<c := of_decide_eq_false (f.trans (decide_eq_false h))
  rw [tick,tick,Nat.min_eq_left (Nat.le_of_lt (earlier _ _ (Nat.le_of_not_gt h))),
    Nat.min_eq_left (Nat.le_of_lt (earlier _ _ (Nat.le_of_not_gt g)))] at t
  have l := unique strictA t
  subst c
  have r : b=d := by
    rcases Nat.lt_trichotomy b d with s|s|s
    · exact False.elim (different s _ _ e)
    · exact s
    exact False.elim (different s _ _ e.symm)
  subst d
  refine ⟨rfl,rfl,?_⟩
  cases p <;> cases q
  · rfl
  · exact False.elim ((subsequent a b).1 (congrArg (fun x => target x (arrivalB b)) e))
  · exact False.elim ((subsequent a b).1 (congrArg (fun x => target x (arrivalB b)) e.symm))
  rfl

private theorem rewind {x y : Row} {t : Nat} (g : agrees x y 0)
    (h : Rule30.run x t=Rule30.run y t) : x=y := by
  have f (n : Nat) : agrees x y (-↑n) := by
    induction n with
    | zero => exact g
    | succ n ih =>
      intro i l
      by_cases k : x i=y i
      · exact k
      have z : Loop.lead x y i := ⟨k,fun j hj => ih _ (by omega)⟩
      exact False.elim ((Loop.carry z t).1 (congrFun h _))
  funext i
  exact f (-i).toNat i (by omega)

theorem retained {a b c d : Nat} {p q : Bool} {t : Nat}
    (h : Rule30.run (input a b p) t=Rule30.run (input c d q) t) :
    a=c ∧ b=d ∧ p=q := by
  apply recover
  apply rewind _ h
  intro i l
  rw [tails _ _ _ _ (Or.inr (by omega)),tails _ _ _ _ (Or.inr (by omega))]

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race
