import Rule30.ForwardLoomSparkDrain

/-! Below the exhaustion boundary there is a forward invariant.
Both token types are written on every full pass, even after
the queue has shrunk to a short cycle. -/
namespace Rule30.ForwardLoom.Spark.Source

def Safe (p m n : Nat) := n+p%2≤m ∧ m<2*n+p%2

theorem keep (p m n : Nat) (h : Safe p m n) :
    Safe (p+m+n) (count p true m) (count (p+m) false n) := by
  simp only [Safe,count,extra,ite_true,Bool.false_eq_true,ite_false] at *
  omega

theorem positive (p m n : Nat) (h : Safe p m n) :
    0<m ∧ 0<n ∧ 0<count p true m ∧ 0<count (p+m) false n := by
  have := keep p m n h
  unfold Safe at *
  omega

theorem infinite (p m n t : Nat) (h : Safe p m n) :
    ¬CTS.halted (atStep (cfg p (tape m n)) t) := by
  induction t using Nat.strongRecOn generalizing p m n with
  | ind t ih =>
    by_cases d : t<2*(m+n)
    · apply before
      change t<(tape m n).length
      rw [length];exact d
    have := positive p m n h
    rw [show t=2*(m+n)+(t-2*(m+n)) by omega,add,pass]
    exact ih _ (by omega) _ _ _ (keep _ _ _ h)

def Line (s : State) := ∃p m n, s=cfg p (tape m n) ∧ Safe p m n

theorem later (s : State) (h : Line s) :
    Line (atStep s s.tape.length) ∧ 4≤s.tape.length := by
  obtain ⟨p,m,n,rfl,a⟩ := h
  have := positive p m n a
  rw [show (cfg p (tape m n)).tape.length=2*(m+n) from length ..,pass]
  exact ⟨⟨_,_,_,rfl,keep p m n a⟩,by omega⟩

theorem recurrent (s : State) (h : Line s) (t : Nat) :
    ∃u,t≤u ∧ Line (atStep s u) := by
  induction t with
  | zero => exact ⟨0,Nat.zero_le _,h⟩
  | succ t ih =>
    obtain ⟨u,l,a⟩ := ih
    obtain ⟨g,d⟩ := later _ a
    exact ⟨u+(atStep s u).tape.length,by omega,by rw [add];exact g⟩

end Rule30.ForwardLoom.Spark.Source
