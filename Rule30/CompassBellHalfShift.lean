import Rule30.CompassBellHalfRead

/-!
Advance two rows in the same frame. One advances an additional
strobe each time a token is received. At every token compare the
two rows from ray −3 leftwards, stopping at the first disagreement.
This index is independent of the earlier row's position.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Halve.Shift
open HeadPilot (q live)
open Ring.Peak (level gap factor divides covers)
open Queue.Half (power)

def First (x : Row) (t u : Nat) (i : Int) : Prop :=
  i<q.source ∧ q.after x t i≠q.after x u i ∧
  ∀ r, i<r → r<q.source → q.after x t r=q.after x u r

theorem First.unique {x : Row} {t u : Nat} {i j : Int}
    (a : First x t u i) (b : First x t u j) : i=j := by
  rcases Int.lt_trichotomy i j with h|h|h
  · exact False.elim (b.2.1 (a.2.2 _ h b.1))
  · exact h
  exact False.elim (a.2.1 (b.2.2 _ h a.1))

theorem First.cells {x : Row} {t u : Nat} {i : Int}
    (a : First x t u i) :
    Rule30.run x (32*t) (i+↑(32*t:Nat))≠Rule30.run x (32*u) (i+↑(32*u:Nat)) := a.2.1

def index (n : Nat) := q.tap (level n)

theorem below (n : Nat) : index n<q.source := by
  have g := q.geometry (level n)
  unfold index
  omega

theorem here (s t : Nat) {n : Nat} (a : 0<n) :
    First (live s) t (t+n) (index n) := by
  have e := ((q.band ..).mp ((q.period (s+t) n (level n)).mpr (covers a)))
  refine ⟨below _,?_,?_⟩
  · have b := Int.le_of_lt (below n)
    rw [Ring.advance,Ring.advance,←Nat.add_assoc,Ring.lower _ _ b,Ring.lower _ _ b]
    obtain ⟨m,v⟩ := factor a
    have f := q.stride (s+t) (level n) (2*m+1)
    rw [decide_eq_true (by omega),Bool.xor_true,←show n=2^level n*(2*m+1) from v] at f
    rw [index,f]
    exact (show ∀ b : Bool,b≠(!b) by decide) _
  intro i l h
  have b := Int.le_of_lt h
  rw [Ring.advance,Ring.advance,←Nat.add_assoc,Ring.lower _ _ b,Ring.lower _ _ b]
  exact (e _ l b).symm

/-- Use the source ray as the initial mark. Lower indices are better. -/
structure Best (n : Nat) (i : Int) : Prop where
  set : i=q.source ∨ ∃ j, 0<j ∧ j≤n ∧ i=index j
  low : ∀ j, 0<j → j≤n → i≤index j

variable {m : Nat} {i : Int}

theorem empty : Best 0 q.source := ⟨.inl rfl,by intros;omega⟩

theorem Best.more (a : Best m i) : Best (m+1) (min i (index (m+1))) := by
  constructor
  · rcases Int.le_total i (index (m+1)) with u|u
    · rw [Int.min_eq_left u]
      exact a.set.imp_right (by rintro ⟨j,b,c,g⟩;exact ⟨j,b,by omega,g⟩)
    rw [Int.min_eq_right u]
    exact .inr ⟨m+1,by omega,by omega,rfl⟩
  intro j hj u
  rcases Nat.eq_or_lt_of_le u with rfl|r
  · exact Int.min_le_right ..
  exact Int.le_trans (Int.min_le_left ..) (a.low j hj (by omega))

theorem less {k n : Nat} (a : 0<k) (b : k<n) (d : power n) :
    index n<index k := by
  obtain ⟨r,rfl⟩ := d
  have f : level (2^r)=r := by
    apply Gray.selected (m:=0)
    rw [Nat.sub_add_cancel (Nat.two_pow_pos _)]
    simp
  have g : level k<r := by
    apply Nat.lt_of_not_ge
    intro h
    exact Nat.not_le.mpr b (Nat.le_of_dvd a ((divides a _).mpr h))
  rw [index,index,f]
  exact q.decreasing g

theorem Best.record (a : Best m i) : index (m+1)<i ↔ power (m+1) := by
  constructor
  · intro lt
    have ge := Nat.le_of_dvd (Nat.succ_pos m) (covers (Nat.succ_pos m))
    rcases Nat.eq_or_lt_of_le ge with e|e
    · exact ⟨level (m+1),e.symm⟩
    have h := a.low (gap (m+1)) (Nat.two_pow_pos _) (Nat.le_of_lt_succ e)
    have f : level (gap (m+1))=level (m+1) := by
      apply Gray.selected (m:=0)
      rw [Nat.sub_add_cancel (show 0<gap (m+1) from Nat.two_pow_pos _),gap]
      simp
    rw [index,f] at h
    exact False.elim (Int.not_lt.mpr h lt)
  intro g
  rcases a.set with rfl|⟨j,b,c,rfl⟩
  · exact below _
  exact less b (by omega) g

end Rule30.Rotor.Front.Pair.Compass.Bell.Halve.Shift
