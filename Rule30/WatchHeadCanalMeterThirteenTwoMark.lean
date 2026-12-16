import Rule30.WatchHeadCanalMeterThirteenTwoLock

/-! The one-site mark switch is a separate comparison on an
original run. The entire preceding clock history is retained. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Two

def assign (x : Row) (v : Bool) := trial (run x 8) 6 (!v)
def changed (x : Row) (v : Bool) := splice (run x) 8 (assign x v)

variable {x : Row} {p : Data}

theorem Start.changedEarlier (a : Start x p) (v : Bool) (i : Nat) (l : i<8) :
    Lower (changed x v i) 0 (11+i) ∧ ¬hit (changed x v i) 0 := by
  rw [changed,splice.left l,←a.genuine]
  exact a.before p p (by have := length p;omega)

theorem Start.reset (a : Start x p) (i : Nat) :
    Lower (changed x false i) 0 (11+i) ∧ ¬hit (changed x false i) 0 := by
  by_cases u : i<8
  · exact a.changedEarlier false i u
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt u)
  rw [changed,splice.right]
  refine ⟨?_,a.block k⟩
  clear u
  induction k with
  | zero => exact (a.port.set false).1.phase (by decide)
  | succ k ih =>
    rw [show 11+(8+(k+1))=11+(8+k)+1 by omega]
    exact ih.next (a.block k)

theorem Start.send (a : Start x p) :
    FirstAt (fun i => hit (changed x true i) 0) 13 ∧
      Drain (changed x true) 1 ∧ Notified (changed x true) 1 := by
  have g : trace (assign x true) 0 6 5 ∧ Fire (run (assign x true) 5) :=
    (a.port.set true).send
  have b (i : Nat) (l : i<13) :
      Lower (changed x true i) 0 (11+i) ∧ ¬hit (changed x true i) 0 := by
    by_cases u : i<8
    · exact a.changedEarlier true i u
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt u)
    rw [changed,splice.right]
    obtain ⟨r,s⟩ := g.1.1 k (by omega)
    exact ⟨r.phase (by omega),s⟩
  have f : Fire (changed x true 13) := by
    rw [changed,show 13=8+5 by decide,splice.right]
    exact g.2
  refine ⟨⟨f.now,fun i l => (b i l).2⟩,
    release (j:=1) (fun i l => ⟨(b i l).1 11,(b i l).1 26⟩) f ?_⟩
  intro k
  rw [show 13*1=8+5 by decide,changed,Nat.add_assoc,splice.right,splice.right,run_add]

theorem Start.switch (a : Start x p) (v : Bool) :
    ((∃t,alarm (changed x v) t) ↔ v=true) ∧
    ((∃t,Meter.alarm (changed x v) t) ↔ v=true) := by
  cases v
  · exact ⟨iff_of_false (fun ⟨_,h⟩ => dormant (fun i _ => (a.reset i).1 11) h) (by decide),
      iff_of_false (fun ⟨_,h⟩ => Thirteen.quiet (fun i _ => (a.reset i).1 26) h) (by decide)⟩
  have r := a.send.2.2
  exact ⟨iff_of_true ⟨_,r.2.1.1⟩ rfl,iff_of_true ⟨_,r.2.2.2.1⟩ rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Two
