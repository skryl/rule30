import Rule30.CompassGrowthCounterRatesJoin

/-!
A single simulation under 0011. A successful high terminal
continues via the three moving probes and visits unbounded amounts
on the very same ordinary orbit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Joint
open Stop (detector)

inductive Rel : Two.Config Label → Row → Prop where
  | start (x y : Nat) (b : Bool) (i : Nat) (l : i≤count x y) :
      Rel (early (state x y b i)) (run (row x y b) i)
  | growth (n : Nat) (s : Beacon.Task) (z : Row) (h : Beacon.VisitAt n s z) :
      Rel (late s) z

def simulation : Two.Realizes program detector where
  Rel := Rel
  finish := by
    intro c z a f
    cases a with
    | growth n s _ _ => exact False.elim (live s f)
    | start x y b i l =>
      have u : i=count x y := Nat.le_antisymm l (Nat.le_of_not_lt (fun d => running x y b d f))
      rw [u,atEnd] at f
      have e := (ends _).mp f
      exact ⟨209*count x y+26-i,by
        rw [←run_add,Nat.add_sub_of_le (by omega : i≤209*count x y+26)]
        exact (deadline x y b e).1⟩
  advance := by
    intro c z a f
    cases a with
    | growth n s z h =>
      rw [late_step]
      exact ⟨Beacon.lag n s,Beacon.progress n s,.growth n _ _ h.next,
        fun t _ g => h.quiet ⟨t,g⟩⟩
    | start x y b i l =>
      by_cases u : i=count x y
      · rw [u,atEnd] at f ⊢
        have e : answer x y b=true :=
          by
            cases r : answer x y b
            · exact False.elim (f ((ends _).mpr r))
            rfl
        rw [e,bridge]
        refine ⟨5,by decide,?_,fun t _ g => (armed x y b e).quiet ⟨t,g⟩⟩
        rw [←run_add]
        exact .growth _ _ _ (continued x y b e)
      have d : i<count x y := by omega
      rw [advanced x y b d]
      refine ⟨1,by decide,?_,?_⟩
      · rw [←run_add];exact .start x y b (i+1) d
      intro t ht g
      rw [←run_add] at g
      exact (placed (script x y) b).safe (Nat.le_refl _) (by unfold count at d;omega :
        i+t≤(script x y).length) g

variable (x y : Nat) (b : Bool)

theorem starts : simulation.Rel (early (initial x y b)) (code.row (input x y b)) := by
  rw [prepared]
  exact .start x y b 0 (Nat.zero_le _)

theorem correct :
    Halts (Two.step program) (Two.stopped program) (early (initial x y b)) ↔
      detector.eventually (code.row (input x y b)) :=
  simulation.correct (starts x y b)

theorem result :
    Halts (Two.step program) (Two.stopped program) (early (initial x y b)) ↔
      answer x y b=false := by rw [correct,prepared,fires]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Joint
