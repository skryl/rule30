import Rule30.WatchHeadCanalCompareHistory

/-! During any pre-alarm run, the whole row determines both
positions and the exact elapsed time. This property does not give
a fixed-radius observer for either position. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare

variable {m n r s d t : Nat}

theorem decode {o : Op} (e : board o m n=board o r s) : m=r ∧ n=s := by
  have a := congrFun e (firstPort o m)
  have b := congrFun e (secondPort o n)
  rw [literal,literal,if_pos (Or.inl rfl)] at a
  rw [literal,literal,if_pos (Or.inr rfl)] at b
  have f : firstPort o m=firstPort o r := by
    split at a
    · rename_i q
      exact q.resolve_right (separate o m s)
    simp at a
  have g : secondPort o n=secondPort o s := by
    split at b
    · rename_i q
      exact q.resolve_left (Ne.symm (separate o r n))
    simp at b
  unfold firstPort origin at f
  unfold secondPort origin at g
  omega

private theorem eastBound (o : Op) (m n : Nat) (i : Int) (l : origin (max m n+1)<i) :
    board o m n i=base i := by
  obtain ⟨j,k,v⟩ := offsets o
  rw [literal,if_neg]
  unfold firstPort secondPort origin at *
  omega



private theorem background (k t : Nat) : Lower (run base t) (origin k) t := by
  induction t generalizing k with
  | zero => exact intact k
  | succ t ih =>
    have e := (ih (k+1)).far 12
    rw [show origin (k+1)-41*↑(12+1:Nat)=origin k by unfold origin;omega] at e
    exact (ih k).next e

theorem drift (t : Nat) (i : Int) : run base t i=base (i-41*↑t) := by
  obtain ⟨k,a,rfl⟩ : ∃ k a : Nat, i=origin k-↑a :=
    ⟨i.toNat,(origin i.toNat-i).toNat,by unfold origin;omega⟩
  rw [background,show origin k-↑a-41*↑t=origin k-↑(a+41*t) by omega,intact]
  suffices h : ∀ j u : Nat, field j (a+41*u)=field (j+u) a by
    exact congrArg Prod.fst (by simpa using (h 0 t).symm)
  intro j u
  induction u generalizing j with
  | zero => simp
  | succ u ih =>
    rw [show a+41*(u+1)=a+41*u+41 by omega,skew,ih,show j+1+u=j+(u+1) by omega]


theorem beyond (m n t : Nat) (i : Int) (g : origin (max m n+1)+t<i) :
    run (board .gt m n) t i=base (i-41*↑t) := by
  rw [←drift]
  induction t generalizing i with
  | zero => exact eastBound _ _ _ _ (by omega)
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

private theorem cancel (e : run (board .gt m n) (d+t)=run (board .gt r s) t) :
    run (board .gt m n) d=board .gt r s := by
  have f := e
  rw [run_add] at f
  apply Classical.byContradiction
  intro h
  apply run_ne_of_bounded (r:=max (origin (max m n+1)+d) (origin (max r s+1))) h _ t f
  intro i l
  have q := congrFun e (i+41*↑t)
  rw [beyond _ _ _ _ (by omega),beyond _ _ _ _ (by omega),
    show i+41*↑t-41*↑(d+t)=i-41*↑d by omega,Int.add_sub_cancel] at q
  rw [beyond _ _ _ _ (by omega),eastBound _ r s _ (by omega),q]


private theorem ordered (p : Clear (board .gt m n) d) (l : t≤d)
    (e : run (board .gt m n) d=run (board .gt r s) t) : m=r ∧ n=s ∧ d=t := by
  have w := cancel (d:=d-t) (by rw [Nat.sub_add_cancel l];exact e :
    run (board .gt m n) (d-t+t)=run (board .gt r s) t)
  have z := fresh (fun i h => p i (by omega)) w
  rw [z,run] at w
  exact ⟨(decode w).1,(decode w).2,by omega⟩

theorem unique (p : Clear (board .gt m n) d) (q : Clear (board .gt r s) t)
    (e : run (board .gt m n) d=run (board .gt r s) t) : m=r ∧ n=s ∧ d=t := by
  rcases Nat.le_total t d with l|l
  · exact ordered p l e
  obtain ⟨a,b,c⟩ := ordered q l e.symm
  exact ⟨a.symm,b.symm,c.symm⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare
