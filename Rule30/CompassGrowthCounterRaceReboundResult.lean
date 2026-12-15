import Rule30.CompassGrowthCounterRaceReboundEqual

/-!
A positive debit can be shortened at arbitrarily late visits.
One changed bit suffices for every subsequent physical branch.
The reader follows the exact trajectory of a genuinely shorter
input from that debit on. The operation can be repeated in the
very next pass on the newly formed front.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound

variable {r : Record} {t m i j : Nat}

theorem DebitAt.legal (v : DebitAt r t m i) (l : i<m) (u : Nat) :
    watch (r.see (t+scan i)) (shorter r t i).row u=(input 0 i).see (scan i+u) := by
  have g := ((initial i).scans v.active (Nat.le_refl _)).seen
  rw [Nat.zero_add] at g
  have a : At (debit i i) (out i) (shorter r t i).row :=
    .debit v.active (Nat.le_refl _) (v.wave.cut l)
  rw [v.seen.station,Record.tick g.started,g.station]
  exact a.equal g.current _

theorem DebitAt.further (v : DebitAt r t m i) (l : i<m) (p : 0<j) (b : j<i/3) :
    let s := shorter r t i
    DebitAt s (Rebound.next i) (i/3) j ∧
    Switch (s.rowAt (Rebound.next i+scan j)) (shorter s (Rebound.next i) j).row j ∧
    Pass (shorter s (Rebound.next i) j) (Rebound.next j) (j/3) ∧
    First (altered s (Rebound.next i) j) (scan i) (Rebound.next i+limit j) ∧
    ∀u,watch (s.see (Rebound.next i+scan j)) (shorter s (Rebound.next i) j).row u=
      (input 0 j).see (scan j+u) := by
  have a := ((v.reuse l).2.2.2.2.1).scans p (Nat.le_of_lt b)
  exact ⟨a,a.switch b,(a.reuse b).2.2.2.2.1,a.retimed b,a.legal b⟩

theorem renewal (m k : Nat) (h : 0<m) :
    Pass (input 0 (m*3^k)) (858*(m*3^k-m)) m := by
  have g : m*3^k/3^k=m := Nat.mul_div_cancel _ (Nat.pow_pos (by decide))
  have p := rounds (m*3^k) k (by rw [g];exact h)
  rwa [g] at p

theorem unbounded (k m i : Nat) (h : 0<i) (l : i<m) :
    let s := input 0 (m*3^k)
    let t := 858*(m*3^k-m)
    let w := shorter s t i
    DebitAt s t m i ∧ Switch (s.rowAt (t+scan i)) w.row i ∧
    Pass w (next i) (i/3) ∧ Seen w (limit i) (halt 0) 0 ∧
    First s.rowAt 0 (t+limit m) ∧ First (altered s t i) 0 (t+limit i) ∧
    ∀ u,watch (s.see (t+scan i)) w.row u=(input 0 i).see (scan i+u) := by
  have v := (renewal m k (by omega)).scans h (Nat.le_of_lt l)
  have g := (v.reuse l).2.2.2.2
  exact ⟨v,v.switch l,g.1,g.2.1,v.original,v.retimed l,v.legal l⟩

theorem two_changes (k m i j : Nat) (l : i<m) (a : 0<j) (b : j<i/3) :
    let s := input 0 (m*3^k)
    let t := 858*(m*3^k-m)
    let u := shorter s t i
    let w := shorter u (next i) j
    Switch (s.rowAt (t+scan i)) u.row i ∧
    DebitAt u (next i) (i/3) j ∧
    Switch (u.rowAt (next i+scan j)) w.row j ∧
    Pass w (next j) (j/3) ∧ Seen w (limit j) (halt 0) 0 ∧
    First (altered u (next i) j) (scan i) (next i+limit j) := by
  have v := (renewal m k (by omega)).scans (by omega : 0<i) (Nat.le_of_lt l)
  obtain ⟨d,g,p,e,_⟩ := v.further l a b
  exact ⟨v.switch l,d,g,p,(d.reuse b).2.2.2.2.2.1,e⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound
