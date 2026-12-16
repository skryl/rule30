import Rule30.CompassGrowthCounterRacePairTagShiftEchoDeckMachine

/-!
Every assignment of the simultaneous raw contacts is possible
on each branch at one common time. The raw contents determine
the logical pending bits through a triangular bijection. One
cell suffices to perturb its own read. Replacing the complete
live strip allows any exact mutation of all pending bits.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Deck

variable {n m c i j t g : Nat} {b : Bool} {v w : Stream}

theorem finite_alarm (a : room n m c) (v w : Stream) :
    Column.first (Column.column (swap n m c false v w)) (stopTime m c+8) := by
  have p (t : Nat) (l : t≤stopTime m c+8) :
      Column.four (Column.column (swap n m c false v w)) t=
        Column.four (Column.line (board n m c false v)) t := by
    rw [Column.four,Column.four,clock_site a v w (.inr (by omega)),clock_site a v w (.inr (by omega)),
      clock_site a v w (.inr (by omega)),clock_site a v w (.inr (by omega))]
  have h := (alarms a v).2
  refine ⟨(p _ (Nat.le_refl _)).trans h.1,?_⟩
  intro t l
  rw [p _ (by omega)];exact h.2 _ l

theorem forever (a : room n m c) (v w : Stream) :
    Column.quiet (Column.column (swap n m c true v w)) := by
  have p : Column.column (swap n m c true v w)=Column.line (board n m c true v) :=
    funext fun _ => clock_site a v w (.inl rfl)
  rw [p]
  exact fun _ => (silent a v _).2

theorem every_pattern (a : sufficient n m c) (b : Bool) (w : Stream) :
    ∃v : Stream,∀j≤m,
      run (row c m b v) (meet m c) (station n m c 1+22*↑(m-j:Nat)+12)=w j ∧
      (state c m b v (phase m c)).tape[position m c b j]?=some (v j) ∧
      (source (input c m b v) (6*phase m c+position m c b j)).tape.head?=some (v j) ∧
      Cut.Reads (feed (run (row c m b v)) n m c) c j b (v j) (v j) (v j) ∧
      Cut.Reads (feed (intervene n m c b v j) n m c) c j b (v j) (v j) (!v j) := by
  let v := assign n m c (meet m c) b w (m+1)
  refine ⟨v,?_⟩
  intro j l
  refine ⟨?_,live a.1 b v l,reaches_head a.1 b v l,Parse.triple a b v l,effect a l b v⟩
  rw [←(layout a.1 l).1]
  exact realizes a.1 _ b w (Nat.le_refl _) (by omega)

theorem every_width (m : Nat) (b : Bool) (target : Stream) :
    let n := scaleFor m
    let c := pairsFor m
    ∃v,∀j≤m,vector n m c (meet m c) b v j=target j ∧
      Cut.Reads (feed (intervene n m c b v j) n m c) c j b (v j) (v j) (!v j) := by
  dsimp only
  refine ⟨assign (scaleFor m) m (pairsFor m) (meet m (pairsFor m)) b target (m+1),?_⟩
  intro j l
  exact ⟨realizes (fits m).1 _ b target (Nat.le_refl _) (by omega),effect (fits m) l b _⟩

theorem arbitrary_rewrite (a : sufficient n m c) (b : Bool) (v w : Stream) :
    let f := feed (swap n m c b v w) n m c
    (∀g,openGroup c m b g → ∃u,report f (11*g)=some u ∧ u.length=6 ∧
      ∀i<6,(switched c m b v w (6*g+i)).tape.head?=u[i]?) ∧
    (∀d,(state c m b v (phase m c)).tape[d]?≠(state c m b w (phase m c)).tape[d]? ↔
      ∃j≤m,d=position m c b j ∧ v j≠w j) ∧
    (Column.sounds (Column.column (swap n m c b v w)) ↔ b=false) := by
  refine ⟨fun _ l => heads (setup a b v) (setup a b w) l,exactly a.1 b v w,?_⟩
  cases b
  · exact iff_of_true ⟨_,(finite_alarm a.1 v w).1⟩ rfl
  refine iff_of_false ?_ (by decide)
  rintro ⟨t,h⟩
  rw [forever a.1 v w t] at h
  contradiction

end Deck

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
