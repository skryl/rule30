import Rule30.DoubleTapeThreeShortBook

/-! Kernel checks of all 6,561 dispatches. Each equality simultaneously
checks one of the eight counter/label cases for all programs. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Short
open Rule30.Two
set_option Elab.async false

open PairTest (Dispatch)
set_option exponentiation.threshold 8192

def axis (x y : Bool) (q : State) := (if x then 4 else 0)+(if y then 2 else 0)+q.val

def target (j : Nat) : Lane :=
  ⟨stripe (3^j) 1 (7-j),stripe (3^j) 2 (7-j)⟩

def column (x y : Bool) (j : Nat) := (book j).get x y

def follow (x y : Bool) (q : State) : Nat → Lane
  | 0 => Lane.start q
  | j+1 => (column x y j).step (follow x y q j)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem outputs (x y : Bool) (q : State) :
    q≠2 → follow x y q 9=target (axis x y q) := by
  decide +revert +kernel

set_option maxHeartbeats 1200000 in
theorem clean (x y : Bool) :
    (column x y 0).one=0 ∧ (column x y 8).one=0 ∧
      ∀ j : Fin 8, ((column x y j).one &&& (column x y (j.val+1)).one)=0 := by
  decide +revert +kernel

def serial (g : Dispatch) : Nat :=
  let a := g false
  let b := g true
  a.a.val+3*a.b.val+9*a.c.val+27*a.d.val+
    81*b.a.val+243*b.b.val+729*b.c.val+2187*b.d.val

theorem bounded (g : Dispatch) : serial g<count := by
  simp only [serial,count]
  omega

theorem coordinate (g : Dispatch) (x y : Bool) (q : State) (l : q≠2) :
    serial g / 3^axis x y q % 3=((g x).value y q).val := by
  have h : q=0 ∨ q=1 := (show ∀ r : State, r≠2 → r=0 ∨ r=1 by decide) q l
  rcases h with rfl|rfl <;> cases x <;> cases y <;>
    simp [serial,axis,PairTest.Fan.value] <;> omega

theorem target_read (g : Dispatch) (x y : Bool) (q : State) (l : q≠2) :
    (target (axis x y q)).read (serial g)=(g x).value y q := by
  have b : width (3^axis x y q) (7-axis x y q)=count := by
    have h : q=0 ∨ q=1 := (show ∀ r : State, r≠2 → r=0 ∨ r=1 by decide) q l
    rcases h with rfl|rfl <;> cases x <;> cases y <;> rfl
  have h : 0<3^axis x y q := Nat.pow_pos (by decide)
  simp only [target,Lane.read,stripeAt _ _ _ _ h (by decide : 1<3),
    stripeAt _ _ _ _ h (by decide : 2<3),b,bounded,true_and,coordinate g x y q l]
  generalize (g x).value y q=r
  exact (show ∀ v : State, (if v.val=1 then (1:State) else if v.val=2 then 2 else 0)=v by decide) r

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Short
