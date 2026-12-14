import Rule30.WatchUnaryChange

/-!
A longer autonomous example. Six decrements and three increments
precede an attempted decrement at zero. One additional leading
block changes this execution into permanent silence.
-/
namespace Rule30.Watched.Control.Edge

def sample := 517720

/-- Selected pass numbers and depths, in temporal order. -/
def itinerary : List (Nat × Nat) :=
  [(0,3),(1,3),(2,2),(7,3),(12,3),(13,2),(23,2),(24,1),(29,2),
   (40,2),(41,1),(46,2),(55,2),(56,1),(66,1),(67,0),(77,0)]

private def atDepth (p : Machine) (t d : Nat) :=
  match reach t p with
  | none => false
  | some q => q.1==d && q.2%128!=50

private def exits (p : Machine) (t : Nat) :=
  match reach t p with
  | none => false
  | some q => decide (stop q)

private def resting (p : Machine) (t : Nat) :=
  match reach t p with
  | none => false
  | some q => decide (q.2%2^13∈Store.Banks.roots false)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
private theorem checked :
    (itinerary.all fun i => atDepth (3,sample) i.1 i.2)=true ∧
    exits (0,sample) 1=true ∧ exits (1,sample) 23=true ∧
    exits (2,sample) 66=true ∧ exits (3,sample) 77=true ∧
    resting (4,sample) 84=true := by decide +kernel

theorem motion (k t d : Nat) (v : (t,d)∈itinerary) :
    ∃ x, valid (k+d,x) ∧ Gap (seed (k+3,sample)) (4*t) (seed (k+d,x)) := by
  have a : atDepth (3,sample) t d=true := List.all_eq_true.mp checked.1 _ v
  unfold atDepth at a
  split at a
  · contradiction
  rename_i q b
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at a
  rw [←a.1]
  exact ⟨q.2,a.2,travel (scale b k)⟩

private theorem exits_at {p : Machine} {t : Nat} (e : exits p t=true) :
    First (seed p) (4*t) := by
  unfold exits at e
  split at e
  · contradiction
  rename_i q h
  exact report h (of_decide_eq_true e)

set_option maxRecDepth 5000 in
theorem times : First (seed (0,sample)) 4 ∧ First (seed (1,sample)) 92 ∧
    First (seed (2,sample)) 264 ∧ First (seed (3,sample)) 308 := by
  obtain ⟨_,a,b,c,d,_⟩ := checked
  exact ⟨exits_at (t:=1) a,exits_at (t:=23) b,exits_at (t:=66) c,exits_at (t:=77) d⟩

theorem above_three (k : Nat) : ¬alarm.eventually (seed (k+4,sample)) := by
  have e := checked.2.2.2.2.2
  unfold resting at e
  split at e
  · contradiction
  rename_i q h
  have a : Store.Banks.Tagged q.2 false (q.2.testBit 1) :=
    ⟨of_decide_eq_true e,rfl⟩
  exact mt (travel (scale h k)).eventual.mp (silent a)

theorem threshold (n : Nat) : alarm.eventually (seed (n,sample)) ↔ n≤3 := by
  obtain ⟨a,b,c,d⟩ := times
  match n with
  | 0 => exact iff_of_true ⟨_,a.1⟩ (by decide)
  | 1 => exact iff_of_true ⟨_,b.1⟩ (by decide)
  | 2 => exact iff_of_true ⟨_,c.1⟩ (by decide)
  | 3 => exact iff_of_true ⟨_,d.1⟩ (by decide)
  | k+4 => exact iff_of_false (above_three k) (by omega)

end Rule30.Watched.Control.Edge
