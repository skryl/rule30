import Rule30.FlareRepeatAlarm

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Repeat
open Fast (Top Clock)
open Binary (age parse Move State)
open Focus.Path (live state)
open Ruler (frame)
open Pulse (Word)
set_option Elab.async false

theorem quietColumn {e : Nat} (l : 6≤e)
    (v : Rounds.shut (Rounds.depart 9 e (bits true) 2)=true) :
    ¬Column.detects (Copy.flip (run (board true) 9) (site 0+↑e)) := by
  let y := Copy.flip (run (board true) 9) (site 0+↑e)
  have z : Armed (run y 2) (site 0) := Rounds.rearmFlip (ready true) (top true)
    (by decide +kernel) (by decide) l
  rintro ⟨t,u⟩
  by_cases g : t<2
  · apply observe.2 (9+t) (by omega)
    unfold Column.pair at u ⊢
    simp (disch := unfold site;omega) only [Rounds.stable] at u
    rw [Nat.add_assoc];exact u
  apply Rounds.silent z (Rounds.track (ready true) (top true) _ (by decide) (by omega)) v
  apply (Column.equivalence z).mp
  refine ⟨t-2,?_⟩
  rw [Column.pair,←run_add,←run_add,←Nat.add_assoc,Nat.add_sub_of_le (by omega)]
  exact u

def erase (i : Int) := Copy.flip (run (board true) 9) i

theorem loss : ¬Column.detects (erase 29) ∧ ¬rings (erase 29) :=
  ⟨quietColumn (e:=20) (by decide) (by decide +kernel),
    silentEdit (e:=20) (by decide) (by decide +kernel)⟩

theorem secondKey : ¬Column.detects (erase 23) ∧ ¬rings (erase 23) :=
  ⟨quietColumn (e:=14) (by decide) (by decide +kernel),
    silentEdit (e:=14) (by decide) (by decide +kernel)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Repeat
