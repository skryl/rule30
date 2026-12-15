import Rule30.CompassGrowthCounterTableSwitch

/-!
Exact sparse replay. Keep the lower edge as a width measurement
and the entire suffix from the active address upwards. The suffix
agrees with a short ordinary run from the current seed. The cells
between the two retained pieces are not asserted to be blank.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table
open Ruler (frame add same)
open HeadContact (Train)
open Scale.Fresh (Ready)

theorem reset (e : Train) (i m : Nat) :
    ∀ j≥e.ray i, frame e.seed (2*e.spacing i*m) j=e.seed j := by
  intro j l
  have r : 2*e.spacing i*m=e.period*(2^i*(2*m)) := by
    rw [Nat.mul_comm 2 (e.spacing i),Nat.mul_assoc,Train.spacing,Nat.mul_assoc]
  rw [r]
  change e.phase (2^i*(2*m)) j=e.seed j
  by_cases a : j=e.ray i
  · have b := (e.bounds i).1
    rw [a,e.value,e.start.2 _ (by unfold Train.ray;omega),
      decide_eq_false (by omega)]
  exact e.armed _ _ _ (by omega)

variable {k : Nat} (p : Program k) {z : Row} {w : Nat}

theorem sparse (h : Ready z (-↑w)) (c : State k) (a : Nat) :
    let d := distance z w k (total c)
    let j := -(w:Int)-↑d
    let t := finish d-amount p c
    let u := launch p z w c
    (frame u.data a (-(u.bound:Int)-2*↑a)=true ∧
      ∀ i< -(u.bound:Int)-2*↑a, frame u.data a i=false) ∧
    ∀ i≥j, frame u.data a i=frame z (t+a) i := by
  let d := distance z w k (total c)
  let b := radix k w (total c)
  let m := pack b c.pc.val (total c) d
  let t := finish d-amount p c
  let j := -(w:Int)-↑d
  have r : ∀ i≥j, frame z (b*m) i=z i := by
    unfold j d b radix
    rw [calibration h,period h]
    exact reset h.train _ _
  refine ⟨((ready p h c).after a).edge,?_⟩
  change ∀ i≥j, frame (frame z (b*m+t)) a i=frame z (t+a) i
  rw [←add,Nat.add_assoc,add]
  exact same r _

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table
