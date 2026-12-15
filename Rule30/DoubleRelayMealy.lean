import Rule30.DoubleRelayPortEntry
import Rule30.DoubleTapePentFiveRun

/-! An injective third symbol encodes any Boolean function of four live
states. The two preceding equal symbols delimit the code on their own.
Only the sender needs to know which function is being evaluated. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Mealy
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

def output (x y : State) := decide (y=0 ∨ y=if x=1 then 2 else if x=2 then 3 else 1)

private def rows : List (List State) := [
  [4,1,2,3],
  [4,1,2,0],
  [4,1,0,3],
  [3,4,1,0],
  [4,0,2,3],
  [4,3,2,1],
  [4,3,1,2],
  [4,3,1,0],
  [2,1,4,3],
  [2,1,4,0],
  [2,4,1,3],
  [2,4,1,0],
  [2,0,4,3],
  [2,3,4,1],
  [2,0,1,3],
  [2,3,1,0]]

private def lookup (a b c d : Bool) (x : State) : State :=
  let i := 8*a.toNat+4*b.toNat+2*c.toNat+d.toNat
  rows[i]![x.val-1]!

def stamp (f : State → Bool) := lookup (f 1) (f 2) (f 3) (f 4)

def recover (m : State → State) (y : State) : State :=
  if y=m 1 then 1 else if y=m 2 then 2 else if y=m 3 then 3 else 4

private theorem checked (a b c d : Bool) (x : State) (h : x≠0) :
    let m := lookup a b c d
    x≠m x ∧ recover m (m x)=x ∧
      output x (m x)=(if x=1 then a else if x=2 then b else if x=3 then c else d) :=
  by decide +revert +kernel

theorem correct (f : State → Bool) (x : State) (h : x≠0) :
    x≠stamp f x ∧ recover (stamp f) (stamp f x)=x ∧ output x (stamp f x)=f x := by
  have e := checked (f 1) (f 2) (f 3) (f 4) x h
  refine ⟨e.1,e.2.1,e.2.2.trans ?_⟩
  have l : x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by clear e f;decide +revert +kernel
  rcases l with rfl|rfl|rfl|rfl <;> rfl

theorem injective (f : State → Bool) {x y : State} (l : x≠0) (u : y≠0)
    (e : stamp f x=stamp f y) : x=y := by
  exact (correct f x l).2.1.symm.trans
    ((congrArg (recover (stamp f)) e).trans (correct f y u).2.1)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Mealy
