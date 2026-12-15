import Rule30.CompassBellPortClock

/-!
Recover the source trajectory and the exact set of alarm times.
On a drained source the phase no longer changes, but neither the
detector nor the continuation needs it then.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Port.Signal
open Pulse (Word)
open Plan (Target)
open Ruler (frame)

variable (p : Target) (w : Word)

def state (j : Nat) := iterateSource CTS.next (CTS.initial p.prog w) j

theorem correspondence (j : Nat) :
    (state p w j).tape=steps p w j ∧
    ((state p w j).tape≠[] → (state p w j).phase=Bell.phase p j) := by
  induction j with
  | zero => exact ⟨rfl,fun _ => Fin.ext (Nat.zero_mod _).symm⟩
  | succ j ih =>
    have e : state p w (j+1)=CTS.next (state p w j) := Span.successor ..
    rw [e,steps,←ih.1]
    generalize state p w j=c at *
    obtain ⟨a,_|⟨b,u⟩⟩ := c
    · exact ⟨rfl,fun g => False.elim (g rfl)⟩
    have f : a=Bell.phase p j := ih.2 (by simp)
    subst a
    refine ⟨?_,fun _ => Fin.ext (rotation p j)⟩
    cases b <;> simp [CTS.next,nextWord,emit]

theorem marked (j : Nat) : Bridge.marked p j (steps p w j) ↔ p.marked (state p w j) := by
  have h := correspondence p w j
  rw [Bridge.marked,Target.marked,←h.1]
  by_cases a : (state p w j).tape=[]
  · simp [a]
  rw [h.2 a]

theorem invariant (j : Nat) :
    readout (limit p w+2*tick p w j) (frame (initial p w) (tick p w j))=
      ⟨p,w,j,(state p w j).tape⟩ := by
  rw [holds,(correspondence p w j).1,decoded]
  rw [←holds]
  apply Span.widened
  rw [initial,encoded]
  exact support _ _

theorem all_ticks (t : Nat) :
    contact (limit p w) (initial p w) t=true ↔
      ∃ j, t=tick p w j ∧ p.marked (state p w j) := by
  rw [continuous]
  exact exists_congr fun j => and_congr_right fun _ => marked p w j

theorem correct :
    Halts CTS.next p.marked (CTS.initial p.prog w) ↔
      ∃ t, contact (limit p w) (initial p w) t=true := by
  constructor
  · rintro ⟨j,h⟩
    exact ⟨tick p w j,(all_ticks ..).mpr ⟨j,rfl,h⟩⟩
  rintro ⟨t,h⟩
  obtain ⟨j,_,g⟩ := (all_ticks ..).mp h
  exact ⟨j,g⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Port.Signal
