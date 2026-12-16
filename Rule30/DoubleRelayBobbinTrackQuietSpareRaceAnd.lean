import Rule30.DoubleRelayBobbinTrackQuietSpareRaceTest

/-! One remote editable bit on each side, a checkerboard through
the west, and a blank gap. A falling edge at site zero occurs iff
both literal inputs are high. No receiver clock or adapter is used. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare.Race
open Watched.Control.Seven.Edge.Shore (stripe Fixed)
set_option Elab.async false

def arm (m : Nat) (b c : Bool) (z : Row) : Row := fun i =>
  if i< -2*↑m then stripe i else if i= -2*↑m then b else
  if i<2*↑m then false else if i=2*↑m then c else if i≤2*↑m+2 then false else z i

def front (m : Nat) (b : Bool) := if b then m else m+1

variable (m : Nat) (b c : Bool) (z : Row) (p : 0<m)
include p

theorem inputs : arm m b c z (-2*↑m)=b ∧ arm m b c z (2*↑m)=c := by
  constructor
  · rw [arm,if_neg (by omega),if_pos rfl]
  rw [arm,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos rfl]

omit p in
theorem individual (b' c' : Bool) (i : Int) (l : i≠ -2*↑m ∨ b=b') (r : i≠2*↑m ∨ c=c') :
    arm m b c z i=arm m b' c' z i := by
  unfold arm
  split <;> try rfl
  split
  next e => exact l.resolve_left (by simp [e])
  split <;> try rfl
  split
  next e => exact r.resolve_left (by simp [e])
  rfl

theorem left : Fixed (arm m b c z) (-2*↑(front m b)) := by
  intro i l
  cases b
  · exact if_pos (by simp only [front,Bool.false_eq_true,↓reduceIte] at l;omega)
  have e : i≤ -2*↑m := l
  rcases (show i< -2*↑m ∨ i= -2*↑m by omega) with t|rfl
  · exact if_pos t
  rw [(inputs m true c z p).1,stripe,decide_eq_true (by omega)]

omit p in
theorem space (i : Int) (a : -2*↑(front m b)<i) (u : i<2*↑m) :
    arm m b c z i=false := by
  cases b
  · simp only [front,Bool.false_eq_true,↓reduceIte] at a
    rw [arm]
    split
    next l => rw [stripe,decide_eq_false (by omega)]
    simp
  change -2*↑m<i at a
  rw [arm,if_neg (by omega),if_neg (by omega),if_pos u]

theorem arriving : Across (arm m b true z) (front m b) m :=
  ⟨by omega,left m b true z p,fun i a u => space m b true z i a u,(inputs m b true z p).2⟩

theorem no_mark : ∀s,run (arm m b false z) s 0=decide (2*front m b≤s) := by
  apply absent (left m b false z p)
  intro i a u
  by_cases h : i<2*↑m
  · exact space m b false z i a h
  have d : front m b≤m+1 := by unfold front;split <;> omega
  rw [arm,if_neg (by omega),if_neg (by omega),if_neg h,if_pos (show i≤2*↑m+2 by omega)]
  simp

theorem safe (h : (b && c)=false) :
    ∀s,run (arm m b c z) s 0=decide (2*min (front m b) (front m c)≤s) := by
  cases c
  · rw [Nat.min_eq_left (by unfold front;cases b <;> simp)]
    exact no_mark _ _ _ p
  have e : b=false := by simpa using h
  subst b
  exact (arriving m false z p).quiet (Or.inr rfl)

omit p in
theorem active (hp : 0<m) :
    First (arm m true true z) (2*m+1) ∧ run (arm m true true z) (2*m) 0=false :=
  (arriving m true z hp).first hp (Or.inl rfl) |>.imp_right (by simp [front])

theorem gate : seen (arm m b c z) ↔ (b && c)=true := by
  cases h : b && c
  · refine iff_of_false ?_ (by decide)
    rintro ⟨s,u,v⟩
    rw [safe m b c z p h,decide_eq_true_eq] at u
    rw [safe m b c z p h,decide_eq_true (by omega)] at v
    contradiction
  have e := Bool.and_eq_true _ _ |>.mp h
  rw [e.1,e.2]
  exact iff_of_true ⟨_,(active m z p).1.1⟩ rfl

theorem minimal : (∀u : Bool,∃s,run (arm m false false z) s 0=u) ∧
    (∀u : Bool,∃s,run (arm m true true z) s 0=u) := by
  constructor
  · intro u
    cases u
    · exact ⟨0,by rw [no_mark _ _ _ p];simp [front];omega⟩
    exact ⟨2*front m false,by rw [no_mark _ _ _ p,decide_eq_true (by omega)]⟩
  intro u
  cases u
  · exact ⟨_,(active m z p).2⟩
  exact ⟨_,(active m z p).1.1.1⟩

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare.Race
