import Rule30.TwoSixValveNativePriority

/-!
The priority operator is a fragment of an ordinary two-counter
program. First test Y. On zero, test X. A positive test decrements
that register and returns to the start. Two zero exits halt.
-/
namespace Rule30.Two.Six.Valve.Native.Priority
open Ruler (frame)
open Ray.Field (Board)
open Track (Machine)

def cascade : Ray.Table 2 := fun q =>
  if q=0 then .decY 0 1 else if q=1 then .decX 0 2 else .halt

def span (y : Nat) := if y=0 then 2 else 1

def target (x y : Nat) := iterateSource (Two.step cascade) ⟨0,x,y⟩ (span y)

def Flags.mode (f : Flags) : Mode :=
  if f.decY then .third else if f.decX then .half else .stay

def Flags.block (f : Flags) : List Nat := [6,f.halt.toNat,6]

def actual (s : Board) (u : Machine 0) := read (frame s.row u.port.now)

/-- The operational interface uses only the three raw signals. -/
def Step (s : Board) (u v : Machine 0) :=
  let f := actual s u
  ∃ b r, Track.Pass s u.port f.block b ∧
    Track.Flow s (Ray.ROM.length 0) f.mode b 0 u.first u.digits r ∧
    v=⟨r,0,u.first+u.digits+3,u.digits+1⟩

variable {s : Board} {x y : Nat} {u v w : Machine 0}

theorem unique (a : Step s u v) (b : Step s u w) : v=w := by
  obtain ⟨_,_,p,d,rfl⟩ := a
  obtain ⟨_,_,q,e,rfl⟩ := b
  rw [←p.unique q] at e
  rw [d.unique e]

theorem decoded (r : Track.Reach (board x y) program (state x y) 0 u) :
    actual (board x y) u=expected x y := natural (loaded r)

/-- A proof witness for the ordinary one-label sweep theorem.
The physical step never reads this witness. -/
def instruction (x y : Nat) : Ray.Table 0 :=
  fun _ => if 0<y then .decY 0 0 else if 0<x then .decX 0 0 else .halt

theorem effect (x y : Nat) :
    let b := Two.step (instruction x y) (state x y)
    b.x=(target x y).x ∧ b.y=(target x y).y ∧
    (Grid.bit (instruction x y) 0=true ↔ Two.stopped cascade (target x y)) := by
  cases y with
  | zero => cases x <;> simp [target,span,iterateSource,Two.step,cascade,
      instruction,state,Grid.bit,Two.stopped,Ray.done]
  | succ y => simp [target,span,iterateSource,Two.step,cascade,
      instruction,state,Grid.bit,Two.stopped,Ray.done]

theorem block (x y : Nat) :
    (expected x y).block=Grid.block (instruction x y) 0 := by
  change [6,(expected x y).halt.toNat,6]=[6,(Grid.bit (instruction x y) 0).toNat,6]
  cases x <;> cases y <;> simp [expected,route,instruction,Grid.bit,Ray.done]

theorem action (x y : Nat) :
    select (0 : Ray.Label 0) (data (input x y) 0) (instruction x y 0) =
      (0,(expected x y).mode) := by
  rw [initial]
  by_cases a : 0<y
  · rw [instruction,if_pos a,select,if_pos ((Six.first x y).2.mpr (by omega))]
    simp [Flags.mode,expected,route,a]
  rw [instruction,if_neg a]
  by_cases b : 0<x
  · rw [if_pos b,select,if_pos ((Six.first x y).1.mpr (by omega))]
    simp [Flags.mode,expected,route,a,b]
  rw [if_neg b,select]
  simp [Flags.mode,expected,route,a,b]

theorem realizes (r : Track.Reach (board x y) program (state x y) 0 u) :
    Step (board x y) u v ↔ Track.Dispatch (board x y) (instruction x y) u v := by
  have e : Track.Encodes (board x y) u (Finite.initial (state x y)) :=
    Track.represented (Loader.calibrated _) (Loader.headed _) r
  have a {z : Track.Line} (h : Track.Listen (board x y) u.port z) :
      Track.branch (board x y) u.port z (instruction x y) u.pc u.first=
        (0,(expected x y).mode) := (e.command _ h).trans (action x y)
  rw [Step,decoded r]
  simp only [block]
  constructor
  · intro h
    obtain ⟨_,k,_⟩ := e.record
    obtain ⟨z,l⟩ := k.known
    refine ⟨z,l,?_⟩
    rw [a l]
    exact h
  rintro ⟨z,l,h⟩
  rw [a l] at h
  exact h

end Rule30.Two.Six.Valve.Native.Priority
