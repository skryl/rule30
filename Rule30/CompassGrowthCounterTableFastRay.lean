import Rule30.CompassGrowthCounterTableFastSwitch

/-!
The address found from the offset seed is exactly the rightmost
change of the corresponding power on the original marker. This
also certifies the independent clipped replay by absolute date.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Fast
open Ruler (frame add front)
open Scale.Fresh (Ready single)
open HeadContact (Train)

theorem mark (e : Train) (i : Nat) :
    Rightmost (frame e.seed (e.spacing i)) e.seed (e.ray i) := by
  have a := (e.bounds i).1
  have b := e.value i 1
  have g := e.armed i 1
  rw [Nat.mul_one] at b g
  constructor
  · change e.phase (2^i) _≠_
    rw [b,e.start.2 _ (by unfold Train.ray;omega)]
    decide
  exact g

theorem offset_ray (k a m : Nat) :
    -(↑(2*a:Nat):Int)-↑(distance (origin a) (2*a) k m)=
      single.train.ray (2*a+level k m) := by
  let n := 2*a+level k m
  have e : single.train.spacing n=2^n := by
    change 2^(-(0:Int)).toNat*2^n=_
    simp
  have f : (fresh a).train.spacing (level k m)=2^n := (period (fresh a) k m).symm
  have b := front (mark single.train n) a
  have d := mark (fresh a).train (level k m)
  rw [e,←add,Nat.add_comm,add] at b
  rw [f] at d
  rw [calibration (fresh a)]
  exact Rightmost.unique d b

theorem digits {k : Nat} (p : Program k) (c : State k) {z : Row} {w : Nat}
    (h : Ready z (-↑w)) :
    (launch p z w c).bound.log2/4=w+level k (total c)+1 := by
  let n := w+level k (total c)
  let b := radix k w (total c)
  let d := distance z w k (total c)
  let g := finish d-amount p c
  have e : b=2^(n+1) := by rw [Nat.pow_succ,Nat.mul_comm];rfl
  have l : n<2^n := Nat.lt_two_pow_self
  have j : total c≤n ∧ w≤n := by unfold n level;omega
  have fit : k<2^n := payload_fit k w (total c)
  have b2 : b=2*2^n := rfl
  have v : d<b := (enough h k _).2.1
  have y : c.pc.val≤k := Nat.le_of_lt_succ c.pc.isLt
  have t : g<2^n := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (enough h k _).2.2
  have a : (launch p z w c).bound=2*b*pack b c.pc.val (total c) d+(w+2*g) := by
    rw [Nat.mul_assoc 2 b]
    change w+2*(b*pack b c.pc.val (total c) d+g)=_
    omega
  exact (locate e (show c.pc.val<b by omega) (show total c<b by omega)
    v (show w+2*g<2*b by omega) a).1

theorem index {k : Nat} (p : Program k) (w : Nat) (c : State k) :
    let u := reference p w c
    let n := 2*offset k w (total c)+level k (total c)
    u.bound.log2/4=n+1 ∧ (header k u.bound).ray=single.train.ray n ∧ w.log2/4≤n := by
  let a := offset k w (total c)
  refine ⟨digits p c (fresh a),?_,?_⟩
  · have y := (duration p (fresh a) c).2
    change (header k (2*a+2*waitFor p (origin a) (2*a) c)).ray=_
    rw [y]
    exact offset_ray k a _
  unfold offset
  omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Fast
