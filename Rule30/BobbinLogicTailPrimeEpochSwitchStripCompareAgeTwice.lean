import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareAgeDepth

/-! The first differing bit of a fixed-age block flips on every
subsequent block of the same duration. Its depth is unchanged at
the odd multiples and strictly increases on doubling. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age

private theorem toggle {a b c : Bool} (h : a≠b) (f : b≠c) : a=c := by
  cases a <;> cases b <;> cases c <;> first | rfl | contradiction

theorem paired {s : Source} {n j : Nat} (r : rank s n j) (m : Nat) :
    agrees (word s m) (word s (n+n+m)) (-3-↑j) := by
  have a := later r m
  have b := later r (n+m)
  rw [Nat.add_assoc]
  intro i h
  by_cases e : i= -3-↑j
  · subst i
    exact toggle a.1 b.1
  exact (a.2 _ (by omega)).trans (b.2 _ (by omega))

theorem odd {s : Source} {n j : Nat} (r : rank s n j) (m : Nat) :
    rank s (n*(2*m+1)) j := by
  induction m with
  | zero => simpa using r
  | succ m ih =>
    have g := paired r (n*(2*m+1))
    rw [show n*(2*(m+1)+1)=n+n+n*(2*m+1) by
      rw [show 2*(m+1)+1=2+(2*m+1) by omega,Nat.mul_add,Nat.mul_two]]
    constructor
    · exact fun eq => ih.1 (eq.trans (g _ (by omega)).symm)
    exact fun i h => (ih.2 _ h).trans (g _ (by omega))

theorem twice {s : Source} {n j : Nat} (r : rank s n j) :
    ∃k,j<k ∧ rank s (n+n) k := by
  have g := paired r 0
  rw [Nat.add_zero] at g
  have p : 0<n+n := by
    by_cases h : n=0
    · subst n
      exact False.elim (r.1 rfl)
    omega
  obtain ⟨k,_,f⟩ := locate s p
  have h := whole (s:=s) (n:=n+n) (fun i l => g i (by omega)) f
  by_cases l : j<k
  · exact ⟨k,l,h⟩
  exact False.elim (h.1 (g _ (by omega)))

theorem quadruple {s : Source} {n j : Nat} (r : rank s n j) :
    ∃k,j/2<k/2 ∧ rank s (n*4) k ∧ first (word s (n*4)) (k/2) := by
  obtain ⟨a,h,u⟩ := twice r
  obtain ⟨b,l,v⟩ := twice u
  rw [show n*4=n+n+(n+n) by omega]
  exact ⟨b,by omega,v,arrival (localDepth v)⟩

private theorem clear (s : Bool) (i : Int) (h : -2<i) :
    (literal s).base i=false := by
  simp only [literal]
  rw [if_neg (by omega),if_neg (by omega)]

theorem literalAligned (s : Bool) (n : Nat) : aligned (literal s) n := by
  let x := (literal s).base
  have fixed (k : Nat) : Cascade.frame x (-2) k 0=x (-2) := by
    induction k with
    | zero => simp [Cascade.frame,Rule30.run]
    | succ k ih =>
      rw [Cascade.update,ih,
        Cascade.ahead _ _ (clear s) _ _ (by decide),
        Cascade.ahead _ _ (clear s) _ _ (by decide)]
      simp
  intro i h
  rw [start]
  by_cases l : i= -2
  · subst i
    have g := fixed n
    rw [Cascade.frame,Int.sub_zero,Int.add_comm] at g
    exact g.symm
  have g := Cascade.ahead x (-2) (clear s) n (-2-i) (by omega)
  rw [Cascade.frame,show (-2:Int)+↑n-(-2-i)=↑n+i by omega] at g
  exact (clear s _ (by omega)).trans g.symm

theorem literalRank (s : Bool) {n : Nat} (pos : 0<n) :
    ∃j,rank (literal s) n j ∧ first (word (literal s) n) (j/2) := by
  obtain ⟨j,_,f⟩ := locate (literal s) pos
  exact ⟨j,whole (literalAligned s n) f,arrival f⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age
