import Rule30.TwoColumnHit

/-!
Simulation for arbitrary finite tables with the same stationary
eleven-cell detector. The initial row is computable per cell.
The later finite-patch theorem does not give an effective cutoff.
-/
namespace Rule30.Two.Column.Path
open Ray (Table State)
variable {m : Nat} (p : Table m)

def Rel (c : State m) (x : Row) := ∃ (s : State m) (b h : Nat),
  covers s b ∧ c=iterateSource (step p) s h ∧
  x=run (initial p s b) (tick s.pc b h) ∧
  ∀ j, j<h → ¬ stopped p (iterateSource (step p) s j)

theorem launch (s : State m) {b : Nat} (l : covers s b) : Rel p s (initial p s b) :=
  ⟨s,b,0,l,rfl,rfl,fun j h => False.elim (Nat.not_lt_zero j h)⟩

private theorem advance (s : State m) (h : Nat) :
    step p (iterateSource (step p) s h)=iterateSource (step p) s (h+1) := by
  induction h generalizing s with
  | zero => rfl
  | succ h ih => exact ih (step p s)

def simulation : Realizes p detector where
  Rel := Rel p
  finish := by
    rintro c x ⟨s,b,h,l,rfl,rfl,v⟩ e
    obtain ⟨t,a,_,g⟩ := (stage p s b (h:=h) l).mpr ⟨e,v⟩
    exact ⟨t-tick s.pc b h,by rw [← run_add,Nat.add_sub_of_le a];exact g⟩
  advance := by
    rintro c x ⟨s,b,h,l,rfl,rfl,v⟩ e
    have u := duration s.pc b h
    refine ⟨tick s.pc b (h+1)-tick s.pc b h,by omega,?_,?_⟩
    · rw [← run_add,Nat.add_sub_of_le (Nat.le_of_lt u)]
      refine ⟨s,b,h+1,l,advance p s h,rfl,?_⟩
      intro j a
      by_cases z : j=h
      · rwa [z]
      exact v j (by omega)
    intro j a g
    rw [← run_add] at g
    exact e ((stage p s b (h:=h) l).mp ⟨_,by omega,by omega,g⟩).1

theorem realizes (s : State m) :
    (simulation p).Rel s (initial p s (capacity s)) :=
  launch p _ (fits s)

theorem correct (s : State m) :
    Halts (step p) (stopped p) s ↔ detector.eventually (initial p s (capacity s)) :=
  (simulation p).correct (realizes p s)

end Rule30.Two.Column.Path
