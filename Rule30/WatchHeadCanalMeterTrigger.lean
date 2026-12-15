import Rule30.WatchHeadCanalMeterCrossing

/-! The sender only has to produce the standard packet at
the last station. The duration of the earlier wait is arbitrary. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter

structure Trigger (y : Nat → Row) (j : Nat) : Prop where
  quiet : ∀t<26*j,Intact y t
  ready : ∀i<j,Ready (y (26*i)) true
  arrival : Arrival (y (26*j))
  future : ∀i,y (26*j+i)=run (y (26*j)) i

variable {y : Nat → Row} {j m : Nat}

theorem triggered (q : ∀t<m,Lower (y t) 41 (11+t)) (g : Pulse (y m) 41)
    (p : ∀t,y (m+t)=run (y m) t) (d : m+117=26*j) : Trigger y j := by
  constructor
  · intro t l
    by_cases h : t<m
    · exact prior (q t h)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    rw [Intact,p]
    exact (g.transfer.1.1 i (by omega)).1.phase (by omega)
  · intro i l
    by_cases h : 26*i<m
    · exact steady (q _ h)
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    rw [e,p]
    exact passing g (by omega) (by omega)
  · rw [←d,p]
    exact contact g
  intro i
  rw [←d,Nat.add_assoc,p,p,run_add]

theorem Trigger.release (a : Trigger y j) : Released y j := by
  refine Meter.release (waiting ?_ (fun i l => (a.ready i l).bit)) a.arrival.ready.low a.future
  intro t l
  rcases Nat.lt_or_eq_of_le l with h|rfl
  · exact a.quiet _ h
  exact a.arrival.1.phase (by omega)

theorem Trigger.cancel (a : Trigger y j) : Active (restore y j) :=
  Meter.cancel a.arrival a.quiet (fun i l => (a.ready i l).bit)

theorem Trigger.physical (a : Trigger y j) :
    operand (y (26*j))=false ∧ tape (y (26*j+19))=[true,false] ∧
    Pair (trial (y (26*j+19)) (-2) true) true ∧
    Single (run (trial (y (26*j+19)) (-2) true) 7) true := by
  have q : Stored (y (26*j+19)) false := by rw [a.future];exact a.arrival.ready.write
  exact ⟨a.arrival.ready.bit,q.pair.1,(q.set true).pair,(q.set true).read⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter
