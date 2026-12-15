import Rule30.TwoSixValveLearnLatch

/-!
A request interface with the reference word erased. The tick
parameters index the semantic trajectory. The running state
of each clock is just the chain in LearnLatch. Every request
from a valid Track port has exactly the same projected result.
-/
namespace Rule30.Two.Six.Valve.Learn
open Ray.Field (Board Calibrated)
open Arithmetic (Tape)
open Track (Port Line Valid First)

structure Position where
  width : Nat
  now : Nat

def strip (u : Port) : Position := ⟨u.width,u.now⟩

def contacts (s : Board) (z : Cursor) (u : Position) (n : Nat) (goal : Tape) (t : Nat) :=
  clock (Pipe.live s (z.sites (u.width-1))) u.width u.now (t-u.now) &&
    decide (∀ j : Fin n, Pipe.live s (z.sites (u.width+j.val)) t=goal j.val)

def Move (s : Board) (u : Position) (lag n : Nat) (goal : Tape) (inc : Nat) (v : Position) :=
  ∃ z, Scan s (u.width+n) z ∧
    ∃ b, Schedule (Pipe.live s (z.sites (u.width-2))) z u.width u.now lag b ∧
      ∃ t, First (contacts s z u n goal) b t ∧ v=⟨u.width+inc,t⟩

variable {s : Board} {u : Port} {z : Line} {n lag i t : Nat} {goal : Tape} {v : Position}

theorem position_eq (h : Valid s u) (g : Track.Found s (u.width+n) z)
    (l : 0<n) (e : Track.launch u z lag≤t) :
    contacts s (project z) (strip u) n goal t=Track.check s z u n goal t := by
  have a : u.now≤t := by unfold Track.launch at e;omega
  have p (j : Fin n) : Pipe.live s (z.sites (u.width+j.val)) t=Pipe.input s t (u.width+j.val) := by
    rw [g.taps h.1 (by omega)];rfl
  apply Bool.eq_iff_iff.mpr
  rw [h.trial g e,contacts,Bool.and_eq_true,decide_eq_true_eq]
  simp only [project,strip,p,g.taps h.1 (show u.width-1<u.width+n by omega),clock_exact h.1]
  exact ⟨fun x => ⟨x.1,fun j d => x.2 ⟨j,d⟩⟩,fun x => ⟨x.1,fun j => x.2 _ j.isLt⟩⟩

theorem position_first (h : Valid s u) (g : Track.Found s (u.width+n) z) (l : 0<n) :
    First (contacts s (project z) (strip u) n goal) (Track.launch u z lag) t ↔
    First (Track.check s z u n goal) (Track.launch u z lag) t := by
  constructor
  · rintro ⟨e,y,t⟩
    rw [position_eq h g l e] at y
    exact ⟨e,y,fun j d p => (position_eq h g l d).symm.trans (t j d p)⟩
  rintro ⟨e,y,t⟩
  exact ⟨e,(position_eq h g l e).trans y,fun j d p => (position_eq h g l d).trans (t j d p)⟩

theorem position_launch (h : Valid s u) (g : Track.Found s (u.width+n) z)
    (l : 0<n) (lag : Nat) :
    Schedule (Pipe.live s ((project z).sites (u.width-2))) (project z)
      u.width u.now lag (Track.launch u z lag) := by
  rw [show (project z).sites (u.width-2)=s.tap (u.width-2) from g.taps h.1 (by omega)]
  exact scheduled h z lag

theorem erase (h : Valid s u) (l : 0<n) :
    Move s (strip u) lag n goal i v ↔
      ∃ q, Track.Move s u lag n goal i q ∧ strip q=v := by
  constructor
  · rintro ⟨r,y,b,e,t,x,rfl⟩
    obtain ⟨z,g⟩ := Track.exists_line h.1 (u.width+n)
    have m := y.unique (discovered h.1 g)
    subst r
    rw [e.unique (position_launch h g l lag)] at x
    exact ⟨_,⟨z,g,t,(position_first h g l).mp x,rfl⟩,rfl⟩
  rintro ⟨_,⟨z,g,t,e,rfl⟩,rfl⟩
  exact ⟨_,discovered h.1 g,_,position_launch h g l lag,t,(position_first h g l).mpr e,rfl⟩

theorem executes (h : Valid s u) (l : 0<n) (lag : Nat) (goal : Tape) (inc : Nat) :
    ∃ v, Move s (strip u) lag n goal inc v ∧
      ∀ w, Move s (strip u) lag n goal inc w → v=w := by
  obtain ⟨q,g⟩ := h.move lag n goal inc
  refine ⟨_,(erase h l).mpr ⟨q,g,rfl⟩,?_⟩
  intro w t
  obtain ⟨r,y,rfl⟩ := (erase h l).mp t
  rw [g.unique y]

end Rule30.Two.Six.Valve.Learn
