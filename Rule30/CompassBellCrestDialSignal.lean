import Rule30.CompassBellCrestDialCone

/-!
All ordinary ticks are covered, including the empty right-hand
program after the last comparison. Only the initial list of pairs
is required to be nonempty.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Dial
open Pulse (Word)
open Watched (alarm)
open Watched.Control (First)

variable {u : Stream} {w : Word} {d t : Nat}

theorem inside (h : ¬Equal u d) : d<u.length := by
  by_cases l : d<u.length
  · exact l
  exact False.elim (h (by rw [Equal,test,List.getElem?_eq_none (by omega)];rfl))

theorem prior (h : ¬Equal u d) : ∃ i,Fault u i := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases g : Live u d
    · exact ⟨d,g,h⟩
    apply Classical.byContradiction
    intro f
    exact g (fun i l => Classical.byContradiction (fun e => f (ih i l e)))

theorem eventual (v : u≠[]) : alarm.eventually (board u w) ↔ ∃ d, Fault u d := by
  constructor
  · rintro ⟨t,g⟩
    apply Classical.byContradiction
    intro f
    have h : Live u (t+1) :=
      fun i _ => Classical.byContradiction (fun e => f (prior e))
    exact silent v h w t (by omega) g
  rintro ⟨i,h⟩
  exact ⟨_,(hit h _).1⟩

theorem timing (v : u≠[]) :
    First (board u w) t ↔ ∃ d, Fault u d ∧ t=400*d+301 := by
  constructor
  · intro e
    obtain ⟨i,h⟩ := (eventual (w:=w) v).mp ⟨t,e.1⟩
    have g := hit h w
    exact ⟨_,h,by
      have b : ¬t<400*i+301 := fun l => g.2 _ l e.1
      have c : ¬400*i+301<t := fun l => e.2 _ l g.1
      omega⟩
  rintro ⟨_,h,rfl⟩
  exact hit h w

theorem verdict (v : u≠[]) : alarm.eventually (board u w) ↔ ∃ i, ¬Equal u i := by
  rw [eventual v]
  exact ⟨fun ⟨i,h⟩ => ⟨i,h.2⟩,fun ⟨_,h⟩ => prior h⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Dial
