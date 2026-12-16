import Rule30.WatchHeadCanalMeterThirteenTrigger

/-! No upper bound on the number of live laps. No assumption on
the non-contact ticks is needed to exclude premature alarms. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen

def requested (x : Row) (j : Nat) := run x (13*j) 1=true

def Waiting (x : Row) (j : Nat) :=
  trace x 0 11 (13*j) ∧ Admitted (run x (13*j))

variable {x : Row} {j k t : Nat}

theorem Admitted.waitFor (a : Admitted x) (d : ∀k<j,¬requested x k) :
    Waiting x j := by
  induction j with
  | zero => exact ⟨⟨fun i l => by omega,a.1⟩,a⟩
  | succ j ih =>
    obtain ⟨h,r⟩ := ih (fun k l => d k (by omega))
    obtain ⟨q,s⟩ := r.next (Bool.eq_false_iff.mpr (d j (by omega)))
    rw [Waiting,Nat.mul_succ,run_add]
    refine ⟨⟨?_,?_⟩,s⟩
    · intro u l
      by_cases g : u<13*j
      · exact h.1 _ g
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt g)
      obtain ⟨f,v⟩ := q.1 i (by omega)
      rw [run_add]
      exact ⟨f.phase (by omega),v⟩
    rw [run_add]
    exact q.2.phase (by omega)

theorem Waiting.intact (w : Waiting x j) (l : t≤13*j) : Lower (run x t) 0 (11+t) := by
  rcases Nat.lt_or_eq_of_le l with r|rfl
  · exact (w.1.1 t r).1
  exact w.1.2

theorem Waiting.beating (w : Waiting x j) (l : t≤13*j) : Beating (run x) t :=
  ⟨w.intact l 11,w.intact l 26⟩

theorem Waiting.lap (w : Waiting x j) (l : k<j) : Lap (run x) k := by
  have h := (w.intact (t:=13*k) (by omega)).phase (u:=11) (by omega)
  refine ⟨singleton h,?_,paired (pairHigh ((w.intact (by omega)).phase (by omega))),
    singleton ((w.intact (by omega)).phase (by omega))⟩
  exact Bool.eq_false_iff.mpr (fun v => (w.1.1 _ (by omega)).2 ⟨h.current,v⟩)

theorem Waiting.release (w : Waiting x j) (v : requested x j) : Released x j := by
  have f : Fire (run x (13*j)) := ⟨w.2.1,v⟩
  exact ⟨⟨f.now,fun i l => (w.1.1 i l).2⟩,fun k l => w.lap l,
    Thirteen.release (fun i l => w.beating (by omega)) f (fun _ => run_add _ _ _)⟩

theorem Admitted.active (a : Admitted x) (d : ∀k,¬requested x k) : Active x := by
  have h (j : Nat) := a.waitFor (j:=j+1) (fun k _ => d k)
  have r (i : Nat) := (h i).beating (t:=i) (by omega)
  exact ⟨fun j => (h j).lap (by omega),r,fun i =>
    ⟨((h i).1.1 i (by omega)).2,dormant (fun k _ => (r k).1),quiet (fun k _ => (r k).2)⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen
