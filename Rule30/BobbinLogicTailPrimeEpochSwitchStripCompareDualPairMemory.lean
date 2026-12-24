import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareDualPairSelect

/-! Two four-cell samples suffice to distinguish all six independent
pins at fixed counts. The earlier signal determines one triple. The
later signal remains triangular in the other three literal pins. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race.Dual.Pair

private theorem extend {x y : Row} {n : Nat} {i : Int} (h : agrees x y (i+1))
    (g : Rule30.run x n (i+↑n)=Rule30.run y n (i+↑n)) : agrees x y i := by
  intro j l
  by_cases m : i=j
  · subst j
    apply Classical.byContradiction
    intro neq
    exact (Loop.carry (i:=i) ⟨neq,h⟩ n).1 g
  exact h j (by omega)

theorem recoverWindow {x y : Row} {t : Nat} (h : agrees x y (site t-2))
    (g : readout x t=readout y t) :
    atSix x (site t)=atSix y (site t) := by
  rw [localRead,localRead,Prod.mk.injEq,Prod.mk.injEq,Prod.mk.injEq] at g
  obtain ⟨a,b,c,_⟩ := g
  rw [show (-2:Int)-↑t=site t-3+↑(t+4:Nat) by unfold site;omega] at c
  rw [show (-2:Int)-↑t-1=site t-4+↑(t+4:Nat) by unfold site;omega] at b
  rw [show (-2:Int)-↑t-2=site t-5+↑(t+4:Nat) by unfold site;omega] at a
  have z := extend (i:=site t-3) (fun i l => h i (by omega)) c
  have w := extend (i:=site t-4) (fun i l => z i (by omega)) b
  have v := extend (i:=site t-5) (fun i l => w i (by omega)) a
  rw [atSix,atSix,v _ (by omega),v _ (by omega),v _ (by omega),
    v _ (by omega),v _ (by omega),v _ (by omega)]

theorem distinctCode {s p e r q f u : Bool} (h : code s p e r=code s q f u) :
    p=q ∧ e=f ∧ r=u := by
  simp [code] at h
  exact h

private theorem rightWindow {a b : Nat} {p e r q f u v w z : Bool}
    (g : readout (input a b p e r q f u) (tick true b)=
      readout (input a b p e r v w z) (tick true b)) : q=v ∧ f=w ∧ u=z := by
  have h : agrees (input a b p e r q f u) (input a b p e r v w z)
      (site (tick true b)-2) := by
    intro i l
    unfold input install
    simp only [if_neg (show i≠site (tick true b)-3 by omega),
      if_neg (show i≠site (tick true b)-4 by omega),if_neg (show i≠site (tick true b)-5 by omega)]
  have k := recoverWindow h g
  rw [bRecord,bRecord] at k
  exact distinctCode k

private theorem leftWindow {a b : Nat} {p e r q f u v w z : Bool}
    (g : readout (input a b p e r q f u) (tick false a)=
      readout (input a b v w z q f u) (tick false a)) : p=v ∧ e=w ∧ r=z := by
  have h : agrees (input a b p e r q f u) (input a b v w z q f u)
      (site (tick false a)-2) := by
    intro i l
    unfold input install
    simp only [if_neg (show i≠site (tick false a)-3 by omega),
      if_neg (show i≠site (tick false a)-4 by omega),if_neg (show i≠site (tick false a)-5 by omega)]
  have k := recoverWindow h g
  rw [aRecord,aRecord] at k
  exact distinctCode k

def samples (x : Row) (a b : Nat) := (readout x (tick false a),readout x (tick true b))

theorem recover {a b : Nat} {p e r q f u v w z j k m : Bool}
    (g : samples (input a b p e r q f u) a b=samples (input a b v w z j k m) a b) :
    p=v ∧ e=w ∧ r=z ∧ q=j ∧ f=k ∧ u=m := by
  rw [samples,samples,Prod.mk.injEq] at g
  have h : readout (input a b p e r q f u) (time a b)=
      readout (input a b v w z j k m) (time a b) := by
    by_cases l : a≤b
    · rw [time,branch,decide_eq_false (by omega),Nat.min_eq_left l]
      exact g.1
    rw [time,branch,decide_eq_true (by omega),Nat.min_eq_right (by omega)]
    exact g.2
  have t := congrArg undo h
  rw [(toffoli _ _ _ _ _ _ _ _).2.2,(toffoli _ _ _ _ _ _ _ _).2.2,
    Prod.mk.injEq,Prod.mk.injEq,Prod.mk.injEq] at t
  by_cases l : a≤b
  · simp only [chosen,if_pos l] at t
    obtain ⟨_,rfl,rfl,rfl⟩ := t
    exact ⟨rfl,rfl,rfl,rightWindow g.2⟩
  simp only [chosen,if_neg l] at t
  obtain ⟨_,rfl,rfl,rfl⟩ := t
  obtain ⟨x,y,i⟩ := leftWindow g.1
  exact ⟨x,y,i,rfl,rfl,rfl⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race.Dual.Pair
