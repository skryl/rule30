import Rule30.DoubleRelayPulseClock

/-! Detect the next movable opening solely by its first local coincidence.
The waiting time is a consequence of the dynamics. -/
namespace Rule30.Two.Feedback.Five.Watch.Wire.Pulse
open Rotor.Front Ruler Routing.Op
open OutPort (Digit Armed)
set_option Elab.async false

variable {x : Row} {s : Int} {u v n m : Nat} {d : Digit} {ds : Tape} {q : Bool}

structure Hop (x : Row) (s : Int) (u : Nat) : Prop where
  hit : flash (run x u) (s-9)=true
  quiet : ∀ t<u, flash (run x t) (s-9)=false

theorem Hop.unique (p : Hop x s u) (a : Hop x s v) : u=v := by
  rcases Nat.lt_trichotomy u v with h|h|h
  · exact absurd p.hit (by rw [a.quiet u h];decide)
  · exact h
  exact absurd a.hit (by rw [p.quiet v h];decide)

theorem now (h : At m x ds q) :
    flash x (site m ds.length)=true ∧ finish x (site m ds.length)=ds.isEmpty := by
  obtain ⟨k,f,e⟩ := field h.live
  have a := lit f
  rw [e] at a
  simpa only [view,localRow,flash,finish,Int.zero_sub,Int.add_comm,Int.sub_eq_add_neg] using a

theorem drift (m n : Nat) : site m (n+1)-9=site m n := by
  unfold site Window.center
  omega

theorem hop (h : At m x (d::ds) q) : Hop x (site m (d::ds).length) 13 := by
  constructor
  · rw [List.length_cons,drift];exact (now h.next).1
  intro t l
  have a := early h.live l
  simp only [flash,view,focus] at a
  rw [flash]
  have r (i j : Int) : i-9-j= -9-j+i := by omega
  simp only [r];exact a

inductive Wait : Row → Int → Nat → Nat → Prop where
  | zero {x s} : Wait x s 0 0
  | next {x s n u v} (p : Hop x s u) (a : Wait (run x u) (s-9) n v) :
      Wait x s (n+1) (u+v)

theorem Wait.unique (p : Wait x s n u) (a : Wait x s n v) : u=v := by
  induction p generalizing v with
  | zero => cases a;rfl
  | next h _ ih =>
    cases a with
    | next g b =>
      obtain rfl := h.unique g
      rw [ih b]

theorem wait (h : At m x ds q) (e : n≤ds.length) :
    Wait x (site m ds.length) n (13*n) := by
  induction n generalizing x q ds with
  | zero => exact .zero
  | succ n ih =>
    cases ds with
    | nil => simp at e
    | cons d ds =>
      rw [Nat.mul_succ,Nat.add_comm (13*n)]
      refine .next (hop h) ?_
      rw [List.length_cons,drift]
      exact ih h.next (by simpa using e)

end Rule30.Two.Feedback.Five.Watch.Wire.Pulse
