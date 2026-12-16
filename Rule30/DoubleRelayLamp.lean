import Rule30.DoubleRelayBadgeLate
import Rule30.DoubleTapePentRise

/-! Encode both a four-entry truth table and an unambiguous empty marker.
All three labels are nonzero while the register is live, all zero otherwise. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Lamp
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

private def rows : List (List State) := [
  [0,4,3,2,1], [0,4,3,1,2], [0,2,3,4,1], [0,3,4,2,1],
  [0,4,1,2,3], [0,2,1,4,3], [0,2,1,4,3], [0,3,4,1,2],
  [0,2,3,4,1], [0,2,1,4,3], [0,3,4,2,1], [0,3,4,1,2],
  [0,3,4,2,1], [0,3,4,1,2], [0,3,4,1,2], [0,3,1,4,2]]

def mark (i : Nat) (x : State) := rows[i]![x.val]!

def labelAt (i : Nat) (q : State) : State :=
  if i=3 ∨ i=7 ∨ i=8 ∨ i=9 then [0,3,4,1,2][q.val]!
  else if i=5 ∨ i=14 then [0,1,2,4,3][q.val]!
  else if i=10 ∨ i=11 then [0,1,3,2,4][q.val]!
  else q

def recover (i : Nat) (y : State) : State :=
  if y=0 then 0 else if y=mark i 1 then 1 else
  if y=mark i 2 then 2 else if y=mark i 3 then 3 else 4

def read (x y : State) :=
  decide ((x=1 ∧ y=3) ∨ (x=2 ∧ (y=1 ∨ y=4)) ∨ (x=3 ∧ y=4) ∨ (x=4 ∧ y=2))

structure Valid (q x y z : State) (b : Option Bool) : Prop where
  first : x=0 ↔ q=0
  last : y=0 ↔ q=0
  sep : x=y ↔ q=0
  restore : z=q
  emit : (if x=0 then none else some (read x y))=b

private theorem checked (a b c d : Bool) (q : State) :
    let i := 8*a.toNat+4*b.toNat+2*c.toNat+d.toNat
    let x := labelAt i q
    let y := mark i x
    (x=0 ↔ q=0) ∧ (y=0 ↔ q=0) ∧ (x=y ↔ q=0) ∧ labelAt i (recover i y)=q ∧
      (if x=0 then none else some (read x y))=
        (if q=0 then none else some (if q=1 then a else if q=2 then b else if q=3 then c else d)) :=
  by decide +revert +kernel

theorem correct (f : State → Bool) (q : State) :
    let i := Badge.mask f
    let x := labelAt i q
    let y := mark i x
    Valid q x y (labelAt i (recover i y)) (Badge.value f q) := by
  obtain ⟨a,b,c,d,e⟩ := checked (f 1) (f 2) (f 3) (f 4) q
  refine ⟨a,b,c,d,e.trans ?_⟩
  have l : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 := by clear a b c d e f;decide +revert +kernel
  rcases l with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem common (m : Nat) (h : m=0 ∨ m=6 ∨ m=12 ∨ m=15) (q : State) :
    labelAt m q=q := by rcases h with rfl|rfl|rfl|rfl <;> rfl

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Lamp
