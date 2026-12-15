import Rule30.HiddenTileHollySpanSimulation

/-! A single contiguous temporal word at the same stationary sensor.
A true empty phase-zero turn always starts the word. -/
namespace Rule30.HiddenTile.Holly.Home.Toggle.Span
open Ivy.Fifo (Word)

def column (x : Row) (t : Nat) :=
  ∀u : Nat,u<208938 → run x (t+u) sensor=run reference (965+u) sensor

variable {x : Row} {a b c : Bool} {ds : Word} {k : Nat}

theorem recognized (h : column x k) : found x k := by
  intro u l
  have e : found reference 965 := confirmed ref.round.shows
  exact (h u (by omega)).trans (e _ l)

theorem Loaded.seen (g : Loaded x a b c ds) (t : Nat) (h : column x t) :
    ∃j,t=anchor j ∧ source a b c ds j=[] := by
  obtain ⟨j,rfl,e⟩ := (Ready.vertical g t).mp (recognized h)
  have s := h 208937 (by decide)
  rw [show anchor j+208937=mark (j+3) by unfold anchor mark period;omega,
    show 965+208937=mark 3 by decide,Ready.pulse g,ref.pulse,
    show state (maps post) 0 4 3=4 by decide] at s
  refine ⟨j,rfl,(matchPair _ _ _ _ _).mp ⟨e,?_⟩⟩
  simpa [reg] using s

theorem Loaded.both (g : Loaded x a b c ds) (z : source a b c ds k=[])
    (h : (k-drain ds)%6=0) : column x (anchor k) ∧ plate.fires (run x (anchor k)) := by
  have l : drain ds≤k := Nat.le_of_not_lt (fun u => nonempty _ _ _ _ u z)
  have r := (unmasked _ _ _ _ _ l).mpr z
  have v : Ready (orbit x k) post 0 4 := by
    rw [Ready,←aligned l h,←r]
    have q := Ready.after g k
    rw [Nat.zero_add] at q
    exact q
  refine ⟨fun u _ => ?_,g.zero z h⟩
  have e := v.compare ref (965+u)
  rw [anchor,Nat.add_assoc,run_add]
  exact Classical.byContradiction (fun a => ((e.mp a).2 rfl))

theorem Loaded.temporal (g : Loaded x a b c ds) :
    Halts CTS.next CTS.halted (CTS.initial rule (seed a b c ds)) ↔ ∃t,column x t := by
  constructor
  · rintro ⟨k,e⟩
    change source a b c ds k=[] at e
    have l : drain ds≤k := Nat.le_of_not_lt (fun u => nonempty _ _ _ _ u e)
    have w (n : Nat) : source a b c ds (k+n)=[] := by
      induction n with
      | zero => exact e
      | succ n ih => rw [show k+(n+1)=k+n+1 by omega,source.step,ih];rfl
    exact ⟨_,(g.both (w ((6-(k-drain ds)%6)%6)) (by omega)).1⟩
  rintro ⟨t,h⟩
  obtain ⟨j,_,v⟩ := g.seen _ h
  exact ⟨j,v⟩

end Rule30.HiddenTile.Holly.Home.Toggle.Span
