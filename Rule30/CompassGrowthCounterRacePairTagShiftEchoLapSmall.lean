import Rule30.DoubleBase
import Rule30.CompassGrowthCounterRacePairTagShiftEchoLapCode

/-!
Kernel-checked small delays used by the replay. In the two-bit
example the free positions before the second bit are a function
of the first alone. The clock row is the same at all four values.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Lap
namespace Small
open Double (power power_sweep)
open Switch (Strip)

variable {n m c j d w D : Nat} {b : Bool} {v : Stream}

theorem calibrate (a : room n (m+1) c) (b : Bool) (e : Payload.span m=d+1)
    (q : w<2^(d+1)) (l : D ∣ delay c) (p : power D w=w)
    (g : ∀t : Fin (d+1),(power t.val w).testBit (d-t.val)=Payload.strip (m+1) v t.val) :
    prepared n m c b v := by
  let X := Payload.port n (m+1)
  let z := row n m c b v
  let y := fun i : Int => w.testBit (i-(X-↑d)).toNat
  have s : Strip y (X-↑d) w := by
    intro i
    unfold y
    rw [show (X-↑d+↑i-(X-↑d)).toNat=i by omega]
  have f : Payload.clear y X := by
    intro i h
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le q (Nat.pow_le_pow_right (by decide) (by omega)))
  have h : ∀t<d+1,run z t X=run y t X := by
    intro t u
    have r := s.after t (d-t)
    rw [Ruler.frame,show X-↑d+↑(d-t:Nat)+↑t=X by omega,←power_sweep,g ⟨t,u⟩] at r
    rw [r]
    exact Payload.loaded _ _ _ (by unfold Payload.span at e ⊢;omega)
  have k := Deck.higher (show Payload.clear z X from Echo.blank a _ _) f h
  have rep : Payload.repeats z X (d+1) D := by
    intro i u
    have r := s.after D (i-(X-↑d)).toNat
    rw [←power_sweep,p,←s,show X-↑d+↑(i-(X-↑d)).toNat=i by omega] at r
    rw [Ruler.same (y:=y) (a:=i) (fun _ t => k _ (by omega)) D i (Int.le_refl _),r,k _ u]
  obtain ⟨l,h⟩ := l
  refine ⟨a,?_⟩
  rw [e,h]
  exact Payload.multiple rep l

def one (x : Bool) : Stream := fun i => x && decide (i=0)
def two (x y : Bool) : Stream := fun i =>
  if i=0 then x else if i=1 then y else x && decide (i=9 ∨ i=10 ∨ i=12)

def stripOne (x : Bool) : Nat := if x then 4 else 6
def stripTwo (x y : Bool) : Nat :=
  if x then (if y then 20476812 else 20476814) else (if y then 27962030 else 27962028)

theorem first (x b : Bool) : prepared 0 0 5 b (one x) := by
  refine calibrate (d:=2) (D:=2) (w:=stripOne x) (by unfold room;decide) b rfl ?_ (by decide) ?_ ?_
  all_goals cases x <;> decide +kernel

theorem second (x y b : Bool) : prepared 19 1 128 b (two x y) := by
  refine calibrate (d:=24) (D:=256) (w:=stripTwo x y) (by unfold room;decide) b rfl ?_ (by decide) ?_ ?_
  all_goals cases x <;> cases y <;> decide +kernel

end Small

end Lap

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
