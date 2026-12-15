import Rule30.DoubleTapeThreeScheduleRun

/-! All 6561 two-label, two-predicate dispatch tables factor as
three ternary maps. The first and last depend only on X's flag.
The middle map depends only on Y's. No operation sees both flags. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.PairTest
open Rule30.Two
set_option Elab.async false

/-- The two live labels in each Y case at a fixed X answer. -/
structure Fan where
  a : State
  b : State
  c : State
  d : State

def Fan.value (f : Fan) (y : Bool) (q : State) :=
  if y then if q=0 then f.c else f.d else if q=0 then f.a else f.b

/-- Choose a label with distinct results across Y if possible.
This label enters the same slot zero in both X cases. -/
def Fan.side (f : Fan) : State := if f.a=f.c then 1 else 0

def Fan.other (f : Fan) (y : Bool) := f.value y (if f.side=0 then 1 else 0)

def third (a b : State) : State :=
  if a≠0 ∧ b≠0 then 0 else if a≠1 ∧ b≠1 then 1 else 2

def Fan.exit (f : Fan) : Map := fun j =>
  let u := f.value false f.side
  let v := f.value true f.side
  if j=0 then u else if j=1 then v else if u=v then f.other false else third u v

def Fan.code (f : Fan) (y : Bool) : State :=
  if f.exit 0=f.other y then 0 else if f.exit 1=f.other y then 1 else 2

abbrev Dispatch := Bool → Fan

def first (g : Dispatch) (x : Bool) : Map := fun q =>
  if q=(g x).side then 0 else if x then 2 else 1

def middle (g : Dispatch) (y : Bool) : Map := fun j =>
  if j=0 then (if y then 1 else 0) else (g (decide (j=2))).code y

def last (g : Dispatch) (x : Bool) := (g x).exit

def merge (g : Dispatch) (x y : Bool) : Map :=
  fun q => last g x (middle g y (first g x q))

private theorem local_result (a b c d q : State) (y : Bool) :
    let f : Fan := ⟨a,b,c,d⟩
    q≠2 →
    f.exit (if q=f.side then (if y then 1 else 0) else f.code y)=f.value y q := by
  decide +revert +kernel

theorem correct (g : Dispatch) (x y : Bool) (q : State) (h : q≠2) :
    merge g x y q=(g x).value y q := by
  have a : middle g y (first g x q)=
      if q=(g x).side then (if y then 1 else 0) else (g x).code y := by
    unfold first
    split
    · exact if_pos rfl
    cases x <;> rfl
  rw [merge,a]
  exact local_result (g x).a (g x).b (g x).c (g x).d q y h

/-- An entire family of dispatches may be loaded independently of
the actual label and of all other input positions. -/
def tables (g : Nat → Dispatch) (x y : Nat → Bool) : Program :=
  fun i => merge (g i) (x i) (y i)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.PairTest
