import Rule30.FlareRepeatSource

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Repeat
open Fast (Top Clock)
open Binary (age parse Move State)
open Focus.Path (live state)
open Ruler (frame)
open Pulse (Word)
set_option Elab.async false

theorem emitted : first (board true) 73 := by
  have c := Rounds.alarm (m:=4) (ready true) (top true) (by decide +kernel)
  exact c

theorem quiet : ¬rings (board false) :=
  Rounds.silent (ready false) (top false) (by decide +kernel)

theorem exactReport (b : Bool) : Column.detects (board b) ↔ b=true := by
  rw [Column.equivalence (ready b)]
  cases b
  · exact iff_of_false quiet (by decide)
  exact iff_of_true emitted.rings rfl

theorem observe : Column.initialPair (board true) 71 :=
  (Column.time (ready true)).mpr emitted

theorem overwrite : Copy.flip (board true) 21=board false :=
  Retry.toggle 0 (j:=12) (by decide)

theorem silentEdit {e : Nat} (l : 6≤e)
    (v : Rounds.shut (Rounds.depart 9 e (bits true) 2)=true) :
    ¬rings (Copy.flip (run (board true) 9) (site 0+↑e)) := by
  let y := Copy.flip (run (board true) 9) (site 0+↑e)
  have z : Armed (run y 2) (site 0) := Rounds.rearmFlip (ready true) (top true)
    (by decide +kernel) (by decide) l
  have f := Rounds.silent z (Rounds.track (ready true) (top true) _ (by decide) (by omega)) v
  rintro ⟨t,u⟩
  by_cases g : t<2
  · apply emitted.2 (9+t) (by omega)
    unfold lit at u ⊢
    simp (disch := unfold site;omega) only [Rounds.stable] at u
    exact u
  apply f
  exact ⟨t-2,by rw [←run_add,Nat.add_sub_of_le (by omega)];exact u⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Repeat
