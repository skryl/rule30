import Rule30.ForwardLoomBeaconEncoding

/-! Exact signal language, including an infinite train of misses
and the case of genuine later marks after a prior lock. -/
namespace Rule30.ForwardLoom.Beacon
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Watched.Control.Seven.Edge.Sound (alarmBit Failed Rings Break)
open Watched.Control.Seven.Edge.Sound.Port (ordinaryWall)

def Leads (f : Stream) (n : Nat) (v : Bool) :=
  f n=some v ∧ ∀j<n,f j=none

variable {f : Stream} {x : Row} {n m : Nat} {v : Bool}

theorem Leads.preset (a : Leads f n v) : Preset (row f) n v :=
  ⟨past a.2,by rw [←a.1];exact entry _ _⟩

theorem Leads.unique (a : Leads f n v) {u : Bool} (b : Leads f m u) : n=m ∧ v=u := by
  obtain e|e|e := Nat.lt_trichotomy n m
  · exact False.elim (by have h := b.2 n e;rw [a.1] at h;contradiction)
  · subst m;exact ⟨rfl,Option.some.inj (a.1.symm.trans b.1)⟩
  have h := a.2 m e
  rw [b.1] at h
  contradiction

theorem earliest (h : f m=some v) : ∃j b,Leads f j b := by
  induction m using Nat.strongRecOn generalizing v with
  | ind m ih =>
    by_cases q : ∃ i<m,∃a,f i=some a
    · obtain ⟨i,l,a,e⟩ := q
      exact ih i l e
    refine ⟨m,v,h,?_⟩
    intro j l
    cases e : f j
    · rfl
    exact False.elim (q ⟨j,l,_,e⟩)

theorem classify (f : Stream) :
    (∃n,Leads f n true ∧ Break (row f) (date n)) ∨
      (Rings (row f) ∧ ¬∃n,Leads f n true) := by
  by_cases q : ∃i b,f i=some b
  · obtain ⟨i,b,h⟩ := q
    obtain ⟨j,w,e⟩ := earliest h
    cases w
    · exact Or.inr ⟨e.preset.never,fun ⟨_,a⟩ => Bool.false_ne_true (e.unique a).2⟩
    exact Or.inl ⟨_,e,e.preset.report⟩
  have r : row f=Canal.Compare.base := by
    have a (j : Nat) : f j=none := by
      cases e : f j
      · rfl
      exact False.elim (q ⟨j,_,e⟩)
    funext i
    simp [row,a,patch]
  exact Or.inr ⟨by rw [r];exact ordinaryWall.2.1,fun ⟨j,a⟩ => q ⟨j,_,a.1⟩⟩

theorem stream (f : Stream) :
    (alarmBit.eventually (row f) ↔ ∃n,Leads f n true) ∧
    (Failed (row f) ↔ ∃n,Leads f n true) := by
  rcases classify f with ⟨n,l,h⟩|⟨r,a⟩
  · exact ⟨iff_of_true ⟨_,h.first.1⟩ ⟨_,l⟩,iff_of_true h.failed ⟨_,l⟩⟩
  exact ⟨iff_of_false r.safe.1 a,iff_of_false r.safe.2 a⟩

end Rule30.ForwardLoom.Beacon
