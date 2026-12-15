import Rule30.ForwardLoomSwitchCode

/-! Four raw operations implement any transformation of the three
states. One command is always 312 ordinary ticks. A single initial
row can run arbitrarily many such commands with no later edits. -/
namespace Rule30.ForwardLoom.Switch
open Rotor.Front.Pair.Compass.Queue.Flare
open Toggle (atSite)

abbrev Command := State → State

def block (f : Command) : Tape :=
  match f .first, f .second, f .third with
  | .first, .first, .first => [.swap, .merge, .merge, .cycle]
  | .first, .first, .second => [.cycle, .merge, .swap, .cycle]
  | .first, .first, .third => [.swap, .cycle, .merge, .cycle]
  | .first, .second, .first => [.swap, .merge, .swap, .cycle]
  | .first, .second, .second => [.merge, .swap, .cycle, .swap]
  | .first, .second, .third => [.swap, .swap, .swap, .swap]
  | .first, .third, .first => [.cycle, .cycle, .merge, .cycle]
  | .first, .third, .second => [.swap, .swap, .cycle, .swap]
  | .first, .third, .third => [.swap, .swap, .merge, .swap]
  | .second, .first, .first => [.merge, .cycle, .cycle, .swap]
  | .second, .first, .second => [.swap, .merge, .cycle, .cycle]
  | .second, .first, .third => [.swap, .cycle, .cycle, .cycle]
  | .second, .second, .first => [.cycle, .merge, .cycle, .cycle]
  | .second, .second, .second => [.merge, .merge, .cycle, .swap]
  | .second, .second, .third => [.cycle, .merge, .cycle, .swap]
  | .second, .third, .first => [.swap, .cycle, .cycle, .swap]
  | .second, .third, .second => [.swap, .merge, .cycle, .swap]
  | .second, .third, .third => [.swap, .cycle, .cycle, .merge]
  | .third, .first, .first => [.swap, .swap, .merge, .cycle]
  | .third, .first, .second => [.swap, .swap, .cycle, .cycle]
  | .third, .first, .third => [.cycle, .cycle, .merge, .swap]
  | .third, .second, .first => [.swap, .swap, .swap, .cycle]
  | .third, .second, .second => [.merge, .swap, .cycle, .cycle]
  | .third, .second, .third => [.swap, .swap, .swap, .merge]
  | .third, .third, .first => [.swap, .cycle, .merge, .swap]
  | .third, .third, .second => [.swap, .swap, .cycle, .merge]
  | .third, .third, .third => [.swap, .swap, .merge, .merge]

theorem block_spec (f : Command) :
    (block f).length=4 ∧ ∀ b, (block f).foldl act b=f b := by
  unfold block
  cases p : f .first <;> cases q : f .second <;> cases r : f .third <;>
    refine ⟨rfl,fun b => ?_⟩ <;> cases b <;> first | exact p.symm | exact q.symm | exact r.symm

def build (w : List Command) := w.flatMap block
def applyTo (b : State) (f : Command) := f b

theorem length (w : List Command) : (build w).length=4*w.length := by
  induction w with
  | nil => rfl
  | cons o w ih =>
    rw [build,List.flatMap_cons,List.length_append,(block_spec o).1]
    change 4+(build w).length=_
    rw [ih,List.length_cons]
    omega

theorem effect (w : List Command) (b : State) :
    (build w).foldl act b=w.foldl applyTo b := by
  induction w generalizing b with
  | nil => rfl
  | cons o w ih =>
    rw [build,List.flatMap_cons,List.foldl_append,(block_spec o).2]
    exact ih (o b)

/-- Two live cells after any prefix identify the updated state on
the actual reporting orbit, even with an arbitrary upper continuation. -/
theorem observe {x : Row} {b : State} (u v : List Command)
    (h : Packet x (base (build (u++v))) b) :
    let i := atSite (front (coast (build (u++v)).length) (build v))
    let y := run (planted (build (u++v)) x) (312*u.length)
    y (i+4)=decide (u.foldl applyTo b=.first) ∧ y (i+2)=decide (u.foldl applyTo b=.third) := by
  have a : build (u++v)=build u++build v := List.flatMap_append
  rw [a] at h ⊢
  rw [←effect,show 312*u.length=78*(build u).length by rw [length];omega]
  exact current _ _ h

theorem report (w : List Command) (b : State) :
    (w.foldl applyTo b=.first → first (row (build w) b) (21736*w.length+16)) ∧
    (w.foldl applyTo b≠.first → ¬rings (row (build w) b)) := by
  have a := time (build w) b
  rw [effect,length,show 5434*(4*w.length)+16=21736*w.length+16 by omega] at a
  exact a

end Rule30.ForwardLoom.Switch
