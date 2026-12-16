import Rule30.DoubleRelayBobbinTrackSevenWheelRuns

/-! Retain any nonempty subset of each maximal run of one receiver role. The representative of an event can be earlier or later, and need not be chosen uniformly. -/
namespace Rule30.TrackChime.Seven.Wheel
open TagRelay TagRelay.Apex
open ForwardLoom.B75.Diagonal (data enable agrees)
open Trio (State)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {p q : Nat → Prop} {r s a b : Nat}

def alike (r s a b : Nat) := (a%7=r ↔ b%7=r) ∧ (a%7=s ↔ b%7=s)
def between (a b t : Nat) := (a≤t ∧ t≤b) ∨ (b≤t ∧ t≤a)

/-- The coverage test checks roles only on genuine high events. -/
def cover (r s : Nat) (p q : Nat → Prop) :=
  ∀i,p i → ∃j,q j ∧ ∀k,between i j k → p k → alike r s i k

theorem exactSubset (inc : ∀i,q i → p i) (h : cover r s p q) (ne : r≠s) :
    pairHits r s q ↔ pairHits r s p := by
  constructor
  · rintro ⟨i,j,⟨x,l,y,z⟩,a,b⟩
    refine close (a:=i) (b:=j) ⟨inc i x,a,l,inc j y,b,?_⟩
    intro t u v e
    obtain ⟨k,f,g⟩ := h t e
    by_cases m : k≤i
    · exact .inl ((g i (by unfold between;omega) (inc i x)).1.mpr a)
    by_cases n : j≤k
    · exact .inr ((g j (by unfold between;omega) (inc j y)).2.mpr b)
    exact False.elim (z k (by omega) (by omega) f)
  rintro ⟨i,j,⟨x,l,y,z⟩,a,b⟩
  obtain ⟨c,m,f⟩ := h i x
  obtain ⟨d,n,g⟩ := h j y
  have ci : c≤i := by
    by_cases u : c<j
    · exact Nat.le_of_not_gt (fun e => z c e u (inc c m))
    have := (f j (by unfold between;omega) y).1.mp a
    omega
  have jd : j≤d := by
    by_cases u : i<d
    · exact Nat.le_of_not_gt (fun e => z d u e (inc d n))
    have := (g i (by unfold between;omega) x).2.mp b
    omega
  refine close (a:=c) (b:=d) ⟨m,(f c (by unfold between;omega) (inc c m)).1.mp a,by omega,
    n,(g d (by unfold between;omega) (inc d n)).2.mp b,?_⟩
  intro k u v e
  by_cases r : k≤i
  · exact .inl ((f k (by unfold between;omega) (inc k e)).1.mp a)
  by_cases w : j≤k
  · exact .inr ((g k (by unfold between;omega) (inc k e)).2.mp b)
  exact False.elim (z _ (by omega) (by omega) (inc k e))

/-- Online sufficient condition. The first of a run is always enough. -/
def Changes (r s : Nat) (p q : Nat → Prop) :=
  ∀i,p i → (∀k,adjacent p k i → ¬alike r s k i) → q i

theorem starts (h : Changes r s p q) : cover r s p q := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro x
    by_cases a : ∃k,adjacent p k i ∧ alike r s k i
    · obtain ⟨k,⟨y,l,_,z⟩,e⟩ := a
      obtain ⟨j,b,g⟩ := ih k l y
      refine ⟨j,b,?_⟩
      intro t m v
      by_cases u : t=i
      · subst t;exact ⟨Iff.rfl,Iff.rfl⟩
      have w : ¬(k<t ∧ t<i) := fun f => z _ f.1 f.2 v
      have f := g t (by unfold between at *;omega) v
      exact ⟨e.1.symm.trans f.1,e.2.symm.trans f.2⟩
    refine ⟨i,h i x (fun k l e => a ⟨k,l,e⟩),?_⟩
    intro t m _
    rw [show t=i by unfold between at m;omega]
    exact ⟨Iff.rfl,Iff.rfl⟩

end Rule30.TrackChime.Seven.Wheel
