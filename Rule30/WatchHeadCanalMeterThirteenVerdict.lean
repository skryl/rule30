import Rule30.WatchHeadCanalMeterThirteenLoop

/-! A local fixed 01 anywhere in time at the entrance is equivalent
to a high request on a singleton step, to an eventual empty command
and to either fixed vertical alarm. Each first date is determined. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen

variable {x : Row} {j k t : Nat}

theorem Admitted.dichotomy (a : Admitted x) : Active x ∨ ∃j,Released x j := by
  by_cases q : ∃j,requested x j
  · right
    obtain ⟨j,h⟩ := q
    have u (m : Nat) (w : requested x m) : ∃i,Released x i := by
      induction m using Nat.strongRecOn with
      | ind m ih =>
        by_cases e : ∃k,k<m ∧ requested x k
        · obtain ⟨k,l,r⟩ := e
          exact ih k l r
        exact ⟨m,(a.waitFor (fun k l g => e ⟨k,l,g⟩)).release w⟩
    exact u j h
  exact .inl (a.active (fun k g => q ⟨k,g⟩))

theorem Active.low (h : Active x) (j : Nat) : ¬requested x j := by
  unfold requested
  rw [(h.1 j).2.1]
  decide

theorem Released.first (h : Released x j) : FirstAt (requested x) j :=
  ⟨h.2.2.1.2.1,fun k l z => Bool.false_ne_true (((h.2.1 k l).2.1).symm.trans z)⟩

theorem Admitted.released (a : Admitted x) (h : First x 0 t) :
    ∃j,t=13*j ∧ Released x j := by
  rcases a.dichotomy with g|⟨j,r⟩
  · exact False.elim ((g.2.2 t).1 h.1)
  refine ⟨j,?_,r⟩
  rcases Nat.lt_trichotomy t (13*j) with l|e|l
  · exact False.elim (r.1.2 t l h.1)
  · exact e
  exact False.elim (h.2 _ l r.1.1)

def empty (x : Row) (j : Nat) := tape (run x (13*j+20))=[]

theorem Released.empty (h : Released x j) : FirstAt (Thirteen.empty x) j := by
  refine ⟨h.2.2.1.2.2.2.2,fun k l => ?_⟩
  rw [Thirteen.empty,show 13*k+20=13*(k+1)+7 by omega]
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt l) with u|u
  · rw [(h.2.1 _ u).2.2.1.1];simp
  rw [show k+1=j by omega,h.2.2.1.2.2.1.1];simp

theorem Admitted.verdict (a : Admitted x) :
    ((∃t,hit (run x t) 0) ↔ ∃j,requested x j) ∧
    ((∃j,empty x j) ↔ ∃j,requested x j) ∧
    ((∃t,alarm (run x) t) ↔ ∃j,requested x j) ∧
    ((∃t,Meter.alarm (run x) t) ↔ ∃j,requested x j) := by
  rcases a.dichotomy with h|⟨j,h⟩
  · have u : ¬∃k,requested x k := fun ⟨k,p⟩ => h.low k p
    refine ⟨iff_of_false (fun ⟨t,p⟩ => (h.2.2 t).1 p) u,iff_of_false ?_ u,
      iff_of_false (fun ⟨t,p⟩ => (h.2.2 t).2.1 p) u,
      iff_of_false (fun ⟨t,p⟩ => (h.2.2 t).2.2 p) u⟩
    rintro ⟨k,p⟩
    rw [empty,show 13*k+20=13*(k+1)+7 by omega,(h.1 (k+1)).2.2.1.1] at p
    contradiction
  have r : ∃k,requested x k := ⟨j,h.first.1⟩
  have q := h.2.2.2
  exact ⟨iff_of_true ⟨_,h.1.1⟩ r,iff_of_true ⟨_,h.empty.1⟩ r,
    iff_of_true ⟨_,q.2.1.1⟩ r,iff_of_true ⟨_,q.2.2.2.1⟩ r⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen
