import Rule30.ForwardLoomDial

/-! Increasing lists of probes compose by concatenation.
The highest-order constraint is applied first. -/
namespace Rule30.ForwardLoom.Dial

def series (f : Nat → Trial) (k : Nat) := (List.range k).map f

theorem seriesAt (f : Nat → Trial) {i k : Nat} (l : i<k) : f i∈series f k :=
  List.mem_map.mpr ⟨_,List.mem_range.mpr l,rfl⟩

theorem ofSeries {f : Nat → Trial} {k : Nat} {a : Trial} (l : a∈series f k) :
    ∃i,i<k ∧ a=f i := by
  obtain ⟨i,p,e⟩ := List.mem_map.mp l
  exact ⟨_,List.mem_range.mp p,e.symm⟩

theorem seriesClear {f : Nat → Trial} {k J : Nat}
    (v : ∀i<k,(f i).valid J)
    (p : ∀i j,i<j → earlier (f i) (f j)) : clear (series f k) J := by
  constructor
  · intro a h
    obtain ⟨i,l,rfl⟩ := ofSeries h
    exact v _ l
  rw [series,List.pairwise_map]
  exact List.pairwise_lt_range.imp (fun {i j} h => p i j h)

theorem join {xs ys : List Trial} {J : Nat}
    (x : clear xs J) (y : clear ys J)
    (u : ∀a∈xs,∀b∈ys,earlier a b) : clear (xs++ys) J := by
  refine ⟨?_,List.pairwise_append.mpr ⟨x.2,y.2,u⟩⟩
  intro a h
  exact (List.mem_append.mp h).elim (x.1 a) (y.1 a)

end Rule30.ForwardLoom.Dial
