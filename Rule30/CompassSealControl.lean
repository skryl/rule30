import Rule30.CompassSealFlood

/-!
Use the SAME row predicate on the two processes. It accepts exactly
the same program steps, at exactly the same physical times. The
conclusion concerns this observer, not the power of Rule 30.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Seal.Flood
open Plan (Target)
open Pulse (Word)

theorem blank (s : Nat) (i : Int) (h : i < left s 0) :
    light s i=false ∧ paint s i=false := by
  rw [light,paint,decide_eq_false (by omega),
    if_pos (by unfold left at h;omega : i<6)] <;> simp

theorem command (p : Target) (w : Word) (t : Nat) :
    Entry (image (initial p w) t) ↔ Entry (run (Bell.input p w) t) := by
  rw [entry]
  constructor
  · rintro ⟨i,j,a,b,h⟩
    rw [only a (edge ..),Rightmost.unique b (front ..)] at h
    exact h
  exact fun h => ⟨_,_,edge ..,front ..,h⟩

theorem signal (p : Target) (w : Word) (t : Nat) :
    image (initial p w) t (right t+3)=run (Bell.input p w) t (right t+3) := by
  rw [exterior _ _ _ (by omega),Clock.raw]

theorem identical (p : Target) (w : Word) (t : Nat) :
    Alarm (image (initial p w) t) ↔ Alarm (run (Bell.input p w) t) := by
  rw [alarm,entry,←signal]
  constructor
  · rintro ⟨i,j,a,b,h⟩
    rw [only a (edge ..),Rightmost.unique b (front ..),observe,Bool.and_eq_true] at h
    exact h
  exact fun h => ⟨_,_,edge ..,front ..,by rw [observe,Bool.and_eq_true];exact h⟩

theorem detects (p : Target) (w : Word) :
    Halts CTS.next p.marked (CTS.initial p.prog w) ↔
    ∃ t, Alarm (image (initial p w) t) := by
  rw [Seal.detects]
  exact exists_congr fun t => (identical p w t).symm

end Rule30.Rotor.Front.Pair.Compass.Seal.Flood
