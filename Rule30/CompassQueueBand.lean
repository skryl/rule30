import Rule30.CompassQueueKeep

/-!
Return detection needs no rank-dependent clock. On a board's fixed
P-tick strobe, equality with an earlier row strictly above ray j
through the source has period exactly 2^j, at every starting phase.
The Boolean comparison is on a finite interval, whose width grows
with j. Equality to the reference is a blank interval test.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue

abbrev Panel := Chime.Panel

namespace Panel
variable (q : Panel)

/-- Compare only the finite band strictly above the ray through the source. -/
def matchesAt (x y : Row) (j : Nat) : Bool :=
  (List.range (q.distance j)).all fun d => x (q.source-d)==y (q.source-d)

def clear (j : Nat) (x : Row) : Bool := q.matchesAt x (q.stream 0) j

def touch (x : Row) (j : Nat) : Prop := q.clear j x=true ∧ x (q.tap j)=true

theorem band (x y : Row) (j : Nat) :
    q.matchesAt x y j=true ↔ ∀ i>q.tap j, i≤q.source → x i=y i := by
  obtain ⟨_,u,_⟩ := q.geometry j
  rw [matchesAt,List.all_eq_true]
  simp only [List.mem_range,beq_iff_eq]
  constructor
  · intro h i a b
    have v := h (q.source-i).toNat (by omega)
    rwa [show q.source-↑(q.source-i).toNat=i by omega] at v
  intro h i hi
  exact h _ (by omega) (by omega)

theorem blank (j : Nat) (x : Row) :
    q.clear j x=true ↔ x q.source=true ∧ ∀ i>q.tap j, i<q.source → x i=false := by
  have a : q.stream 0 q.source=true := by
    rw [q.fromSeed,Nat.mul_zero,Nat.zero_add,Ruler.frame,
      show q.source+↑(1:Nat)=q.e.site-1 by unfold Tally.Board.source;omega]
    exact (q.e.start.after 1).1
  have b (i : Int) (hi : i<q.source) : q.stream 0 i=false := by
    rw [q.fromSeed,Nat.mul_zero,Nat.zero_add,Ruler.frame]
    exact (q.e.start.after 1).2 _ (by unfold Tally.Board.source at hi;omega)
  have u := q.geometry j
  rw [clear,q.band]
  constructor
  · intro h
    exact ⟨(h _ (by omega) (Int.le_refl _)).trans a,
      fun i lo hi => (h _ lo (by omega)).trans (b i hi)⟩
  rintro ⟨h,v⟩ i lo hi
  by_cases z : i=q.source
  · rw [z,h,a]
  rw [v _ lo (by omega),b _ (by omega)]

theorem period (s d j : Nat) :
    q.matchesAt (q.stream (s+d)) (q.stream s) j=true ↔ 2^j ∣ d := by
  rw [q.band]
  constructor
  · intro h
    by_cases z : d=0
    · rw [z];exact Nat.dvd_zero _
    let i := Gray.index (d-1)
    obtain ⟨m,e⟩ := Gray.boundary (d-1)
    have v : 2^i*(2*m+1)=d := by rw [←e,Nat.sub_add_cancel (by omega)]
    by_cases p : i<j
    · have a := q.geometry i
      have u := h _ (q.decreasing p) (by omega)
      rw [←v,q.stride,decide_eq_true (by omega),Bool.xor_true] at u
      simp at u
    rw [←v]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega)) _
  rintro ⟨k,rfl⟩ i hi _
  exact q.periodic _ _ k i hi

theorem reset (d j : Nat) : q.clear j (q.stream d)=true ↔ 2^j ∣ d := by
  simpa [clear] using q.period 0 d j

theorem tagged (j m : Nat) : q.touch (q.stream (2^j*(2*m+1))) j := by
  refine ⟨(q.reset _ _).mpr (Nat.dvd_mul_right ..),?_⟩
  rw [q.active]
  exact decide_eq_true (by omega)

theorem unique {x : Row} {j k : Nat} (a : q.touch x j) (b : q.touch x k) : j=k := by
  have u := (q.blank _ _).mp a.1
  have v := (q.blank _ _).mp b.1
  have h := q.geometry j
  have g := q.geometry k
  by_cases p : j<k
  · have := v.2 _ (q.decreasing p) (by omega)
    rw [a.2] at this;contradiction
  by_cases p : k<j
  · have := u.2 _ (q.decreasing p) (by omega)
    rw [b.2] at this;contradiction
  omega

end Panel
end Rule30.Rotor.Front.Pair.Compass.Queue
