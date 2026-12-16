import Rule30.FlareScrubPad

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Scrub
open Fast (Top Clock)
open Binary (age parse Move State)
open Focus.Path (live state)
open Ruler (frame)
open Pulse (Word)
set_option Elab.async false
open Repeat (loop tape date ongoing marked firstSteps)

private theorem lock {x : Row} {n y m : Nat}
    (h : Armed x (site n)) (a : Top x (site n) y)
    (z : Rounds.waits Rounds.shut m y=true) : ¬rings x := by
  induction m generalizing x y with
  | zero => exact Rounds.silent h a z
  | succ m ih =>
    rw [Rounds.waits,Bool.and_eq_true,beq_iff_eq] at z
    have p := ih (h.rearmed ((Rounds.reading h a).trans z.1))
      (Rounds.path h a (t:=11) (by decide)) z.2
    rintro ⟨t,u⟩
    by_cases g : t<11
    · exact (h.prefix t (by omega)).1.quiet (by unfold site;omega)
        (by unfold site;omega) u
    exact p ⟨t-11,by rw [←run_add,Nat.add_sub_of_le (by omega)];exact u⟩

variable (l : Bool)

theorem alarm : first (seed l true) 381 := by
  have h := Rounds.alarm (m:=5) (dock l true).1 (dock l true).2
    (by cases l <;> decide +kernel)
  have q := first.shift (u:=11) (t:=370) (x:=seed l true) h (fun t v =>
    ((ready l true).prefix t (by omega)).1.quiet (by unfold site;omega)
      (by unfold site;omega))
  exact q

theorem pair : Column.initialPair (seed l true) 379 :=
  (Column.time (ready l true)).mpr (alarm l)

theorem silent : ¬rings (seed l false) := by
  have u := lock (m:=3) (dock l false).1 (dock l false).2
    (by cases l <;> decide +kernel)
  rintro ⟨t,q⟩
  by_cases h : t<11
  · exact ((ready l false).prefix t (by omega)).1.quiet (by unfold site;omega)
      (by unfold site;omega) q
  exact u ⟨t-11,by rw [←run_add,Nat.add_sub_of_le (by omega)];exact q⟩

theorem verdict (b : Bool) : Column.detects (seed l b) ↔ b=true := by
  rw [Column.equivalence (ready l b)]
  cases b
  · exact iff_of_false (silent l) (by decide)
  exact iff_of_true (alarm l).rings rfl

theorem vetoLater : ¬rings (run (changedHead l) 2) :=
  lock (m:=2) (dockVeto l).1 (dockVeto l).2 (by cases l <;> decide +kernel)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Scrub
