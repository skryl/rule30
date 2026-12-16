import Rule30.DoubleRelayMealySwitch

/-! All five station labels can survive a read. Zero marks empty.
With four live states, one truth table requires a permutation of
the two highest register labels. The receiver is fixed throughout. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Badge
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

private def rows : List (List State) := [
  [4,3,1,0,2],
  [4,3,1,2,0],
  [4,3,0,1,2],
  [2,3,4,1,0],
  [4,0,3,2,1],
  [1,4,3,2,0],
  [4,0,3,1,2],
  [2,4,3,1,0],
  [4,2,1,0,3],
  [3,2,1,4,0],
  [4,2,0,1,3],
  [3,2,4,1,0],
  [4,2,3,0,1],
  [1,2,3,4,0],
  [1,2,3,4,0],
  [4,2,3,1,0]]

def mask (f : State → Bool) :=
  8*(f 1).toNat+4*(f 2).toNat+2*(f 3).toNat+(f 4).toNat

def value (f : State → Bool) (q : State) : Option Bool := if q=0 then none else some (f q)
def read (x y : State) : Option Bool :=
  if x=0 then none else some (decide (y=if x=1 then 2 else if x=2 then 3 else if x=3 then 1 else 0))

def labelAt (i : Nat) (q : State) : State :=
  if i=14 then (if q=3 then 4 else if q=4 then 3 else q) else q

def mark (i : Nat) (x : State) := rows[i]![x.val]!
def recover (i : Nat) (y : State) : State :=
  if y=mark i 0 then 0 else if y=mark i 1 then 1 else
  if y=mark i 2 then 2 else if y=mark i 3 then 3 else 4

private theorem checked (a b c d : Bool) (q : State) :
    let i := 8*a.toNat+4*b.toNat+2*c.toNat+d.toNat
    let x := labelAt i q
    let y := mark i x
    x≠y ∧ labelAt i (recover i y)=q ∧
      read x y=if q=0 then none else some (if q=1 then a else if q=2 then b else if q=3 then c else d) :=
  by decide +revert +kernel

theorem correct (f : State → Bool) (q : State) :
    let i := mask f
    let x := labelAt i q
    let y := mark i x
    x≠y ∧ labelAt i (recover i y)=q ∧ read x y=value f q := by
  have e := checked (f 1) (f 2) (f 3) (f 4) q
  refine ⟨e.1,e.2.1,e.2.2.trans ?_⟩
  have l : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 := by clear e f;decide +revert +kernel
  rcases l with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem pendingAt (i : Nat) (b : Bool) : labelAt i (pending b)=pending b := by
  unfold labelAt;split <;> cases b <;> rfl

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Badge
