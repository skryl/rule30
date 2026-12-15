import Rule30.CompassBellPortPair

/-!
A generated bit triggers the same raw test used throughout the
first pop, the append, the return to the head and the second pop.
Blindly holding the address fixed would give an earlier report.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Port.Signal
open Plan (Target)
open Ruler (frame)

def two : Target where
  prog := ⟨2,by decide,fun i => if i.val=0 then [true] else []⟩
  mark := ⟨1,by decide⟩
  width := 2
  expands := by decide
  fits := by intro i;dsimp;split <;> decide

theorem dates :
    date two 0 [true]=3872 ∧ pop two 0 true []=224 ∧
    date two 1 [true]=239616 ∧ tick two [true] 1=235744 ∧
    tick two [true] 2=258272 ∧ steps two [true] 1=[true] ∧ steps two [true] 2=[] := by
  decide +kernel

theorem generated (t : Nat) :
    contact (limit two [true]) (initial two [true]) t=true ↔ t=235744 := by
  rw [continuous]
  have e (k : Nat) : steps two [true] (k+2)=[] := by
    induction k with
    | zero => exact dates.2.2.2.2.2.2
    | succ k ih => rw [show k+1+2=k+2+1 by omega,steps,ih,nextWord]
  constructor
  · rintro ⟨_|⟨_|j⟩,rfl,h⟩
    · exact False.elim ((by decide : Bell.phase two 0≠two.mark) h.1)
    · exact dates.2.2.2.1
    rw [show j+1+1=j+2 by omega,e] at h
    exact False.elim (by simp [Bridge.marked] at h)
  rintro rfl
  exact ⟨1,dates.2.2.2.1.symm,⟨rfl,rfl⟩⟩

theorem alias :
    alarm (tag two []) 0 (frame (initial two []) 352)=true ∧
      ∀ t, contact (limit two []) (initial two []) t=false := by
  constructor
  · rw [initial,encoded,←Ruler.add,read,Hit]
    decide +kernel
  intro t
  rw [←Bool.not_eq_true,continuous]
  rintro ⟨j,_,h⟩
  have e (j : Nat) : steps two [] j=[] := by
    induction j with
    | zero => rfl
    | succ j ih => rw [steps,ih,nextWord]
  simp [e,Bridge.marked] at h

end Rule30.Rotor.Front.Pair.Compass.Bell.Port.Signal
