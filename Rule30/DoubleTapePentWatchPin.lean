import Rule30.DoubleTapePentWatchFlow

/-! At the third pass, every literal is physically present on the
old command pin. All later commands are separated from this bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Watch
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false


open Two.Feedback Two
open Reach.First.Flow (Stages)
variable {x y : Row} {q : State} {d : Bool} {α : Type}

theorem literal_pin (l : Down x ((pad (literal d)).make y)) (h : Mode x q) :
    run x 533 (-249)=d := by
  have a := Loop.released (p:=pad (literal d)) l h
  unfold pad at a
  have e := a.split.1
  unfold literal at e
  have f := e.front.1
  rw [atPort,exposed] at f
  exact f

theorem pulse (f : Stages α) (v : α → Bool) (b : Bool) (i : Nat) :
    run (test f v b) (19698*i+13665) (-249)=Barrington.read v (Flow.pin f i) := by
  have a := (Stream.execute (stream (plan f v)) (Circuit.request b) (3*i+2)).1
  have m := a.prepared
  rw [third,clock] at m
  have z := a.2
  rw [clock] at z
  rw [test,row,show 19698*i+13665=6566*(3*i+2)+533 by omega,run_add]
  exact literal_pin (d:=Barrington.read v (Flow.pin f i)) m z

open Reach.First.Global (stages)
open Barrington.Uniform (values)
open Ray (Table)
variable {m : Nat}

theorem pin (p : Table m) (s : Ray.State m) (b : Bool) (i : Nat) :
    run (machine p s b) (19698*i+13665) (-249)=
      Barrington.read (values p s) (Flow.pin stages i) := pulse _ _ _ _

theorem unbounded (p : Table m) (s : Ray.State m) :
    Halts (Two.step p) (stopped p) s ↔
    ∀ t, ∃ u, t≤u ∧ alarm.fires (run (machine p s true) u) := by
  constructor
  · intro h t
    obtain ⟨k,g⟩ := (Universal.stable p s).mp h
    let i := k+t
    have v := (Universal.sample _ _ _ _).mp (g i (by unfold i;omega))
    have l := Flow.bound stages i
    refine ⟨date stages i,?_,(exact_time _ _ _ _).mpr ⟨_,rfl,v⟩⟩
    unfold date i at *
    omega
  intro h
  obtain ⟨u,_,e⟩ := h 0
  exact (eventually p s).mpr ⟨u,e⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Watch
