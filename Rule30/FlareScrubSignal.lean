import Rule30.FlareScrubRead

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Scrub
open Fast (Top Clock)
open Binary (age parse Move State)
open Focus.Path (live state)
open Ruler (frame)
open Pulse (Word)
set_option Elab.async false
open Repeat (loop tape date ongoing marked firstSteps)

/-- Diagnostic histories. Begin on the ordinary active installation.
Erase the first copy at 5 if loss is set. Optionally remove the
regenerated head at tick 9, then continue forever without changes. -/
def history (loss veto : Bool) (t : Nat) : Row :=
  if t<5 then run (seed false true) t
  else if veto && decide (9≤t) then run (changedHead loss) (t-9)
  else run (seed loss true) t

def sees (x : Nat → Row) (t : Nat) := x t 2=false ∧ x (t+1) 2=false

variable (l : Bool)

theorem early (t : Nat) (h : t<5) (i : Int) (b : i<9) :
    run (seed false true) t i=run (seed l true) t i :=
  (((ready false true).prefix t (by omega)).1 i b).trans
    (((ready l true).prefix t (by omega)).1 i b).symm

theorem spilled : history true false 5=drop := by
  rw [scrubbed];rfl

theorem headAfter : history true false 9 183=false ∧
    history true true 9 183=true := by
  have e := (genuine true).2.2
  change run (seed true true) 9 183=false ∧ changedHead true 183=true
  exact ⟨e,by simp [changedHead,Copy.flip,e]⟩

theorem constant (t : Nat) :
    history l false t 2=run (seed l true) t 2 := by
  rw [history]
  split
  · exact early l t ‹_› _ (by decide)
  rfl

theorem received : sees (history l false) 379 ∧
    ∀ t<379, ¬sees (history l false) t := by
  have q (t : Nat) : sees (history l false) t ↔ Column.pair (seed l true) t := by
    rw [sees,constant,constant];rfl
  exact ⟨(q _).mpr (pair l).1,fun t b e => (pair l).2 t b ((q t).mp e)⟩

theorem follows (t : Nat) (h : 9≤t) :
    history l true t=run (changedHead l) (t-9) := by
  simp [history,show ¬t<5 by omega,h]

theorem shielded (t : Nat) (h : t≤11) :
    history l true t 2=run (seed l true) t 2 := by
  by_cases z : 9≤t
  · rw [follows l t z]
    have r := Rounds.stable (x:=seed l true) (n:=0) (i:=9) (e:=174)
      (t-9) 2 (by unfold site;omega)
    rw [Nat.add_sub_of_le z] at r
    exact r
  rw [history]
  split
  · exact early l t ‹_› _ (by decide)
  simp [z]

theorem noReport (t : Nat) : ¬sees (history l true) t := by
  by_cases z : t<11
  · rw [sees,shielded l _ (by omega),shielded l _ (by omega)]
    exact (pair l).2 t (by omega)
  intro e
  apply vetoLater l
  apply (Column.equivalence (dockVeto l).1).mp
  refine ⟨t-11,?_⟩
  rw [sees,follows l _ (by omega),follows l _ (by omega)] at e
  rw [Column.pair,←run_add,←run_add,show 2+(t-11)=t-9 by omega,
    show 2+(t-11+1)=t+1-9 by omega]
  exact e

theorem exactTrial (v : Bool) : (∃ t, sees (history l v) t) ↔ v=false := by
  cases v
  · exact iff_of_true ⟨_,(received l).1⟩ rfl
  exact iff_of_false (fun ⟨_,u⟩ => noReport l _ u) (by decide)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Scrub
