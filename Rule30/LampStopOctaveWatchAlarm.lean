import Rule30.LampStopOctaveWatchInput

/-!
An intrinsic first alarm whose time measures the number of high states.
Ordinary no-hit runs reject at every tick, including after the program.
The one program and cap work for all eight launch states.
-/
namespace Rule30.LampStop.Octave.Watch
open HiddenFollow.Phase
open Lookup (pin elapsed dispatch)

def stopped : Bool → List Unary.Op → Prop
  | _,[] => False
  | d,a::u => a.apply d=true ∨ stopped (a.apply d) u

theorem count (d : Bool) (u : List Unary.Op) : stopped d u ↔ 0<tally d u := by
  induction u generalizing d with
  | nil => simp [stopped,tally]
  | cons a u ih =>
    rw [stopped,tally,ih]
    cases a.apply d <;> simp <;> omega

def first (x : Row) (t : Nat) :=
  detector.fires (run x t) ∧ ∀r,r<t → ¬detector.fires (run x r)

variable {i : Fin 8} {v : List Op} {d : Bool}

theorem hit (u : List Unary.Op) (e : execute v i=pin d) (l : 0<tally d u) :
    first (board i v u) (elapsed v+stamp (elapsed v) u.length (tally d u)) := by
  have g := installed i v u e
  obtain ⟨w,p⟩ := shorter (elapsed v) u _ l (limit d u)
  rw [p] at g
  obtain ⟨f,q⟩ := high (elapsed v) d u
  have h := g.first f
  rw [q,←run_add] at h
  refine ⟨h.1,?_⟩
  intro t b
  by_cases a : t<elapsed v
  · exact early i v u t a
  have z := h.2 (t-elapsed v) (by omega)
  rwa [←run_add,Nat.add_sub_of_le (by omega)] at z

theorem miss (u : List Unary.Op) (e : execute v i=pin d) (l : tally d u=0) (t : Nat) :
    ¬ detector.fires (run (board i v u) t) := by
  by_cases a : t<elapsed v
  · exact early i v u t a
  obtain ⟨f,q⟩ := low (elapsed v) d u l
  have z := (installed i v u e).none f q (t-elapsed v)
  rwa [←run_add,Nat.add_sub_of_le (by omega)] at z

theorem alarm (u : List Unary.Op) (e : execute v i=pin d) :
    detector.eventually (board i v u) ↔ stopped d u := by
  rw [count]
  constructor
  · rintro ⟨t,h⟩
    exact Nat.pos_of_ne_zero (fun l => miss u e l t h)
  exact fun l => ⟨_,(hit u e l).1⟩

theorem result (i : Fin 8) (v : List Op) (f : Fin 8 → Bool) (u : List Unary.Op) :
    let d := f (execute v i)
    let p := dispatch v f
    let x := board i p u
    (detector.eventually x ↔ stopped d u) ∧
    (stopped d u → first x (elapsed p+stamp (elapsed p) u.length (tally d u))) := by
  have e : execute (dispatch v f) i=pin (f (execute v i)) := by
    rw [dispatch,execute_append,correct]
  exact ⟨alarm u e,fun h => hit u e ((count _ _).mp h)⟩

end Rule30.LampStop.Octave.Watch
