import Rule30.CompassQueueFlareLateSwap

/-! Locate taps one, four and nine. Tap nine is the lower
boundary of a complete one-symbol parse at address three. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late.Swap
open ForwardLoom
open ForwardLoom.Switch (Tape)
open Watched.Control.Motion.Vault (Ray.walk)
open Fast (Clock Top raw)
open Ruler (frame)

variable (v : Tape) (b : Option Bool)

theorem plate : Base (board v b) (left v) 20 := by
  exact fun i h => lower v i h

theorem wall : Base (board v b) (left v-116) 47 := by
  intro i hi
  rw [plate _ _ _ (by omega)]
  apply same
  omega

theorem top : Top (board v b) (coord v 8) (fuel b) := by
  intro i
  rw [board,higher]
  exact (supplied b).high i

theorem upper : Top (board v b) (coord v 71) (high b) := by
  have e := (top v b).higher 63
  rw [show coord v 8+↑(63:Nat)=coord v 71 by unfold coord;omega,
    fuel,Nat.shiftRight_eq_div_pow,Nat.mul_add_div (by decide : 0<2^63),
    show 0x1c3f7353c1cdcca4/2^63=0 from rfl,Nat.add_zero] at e
  exact e

private theorem checks :
    let y := high b
    Ray.walk y 2>>>8=y>>>8 ∧ Ray.walk y 32=y ^^^ 1 ∧
    Ray.walk (y>>>5) 4=(y>>>5) ^^^ 1 ∧
    (List.ofFn fun i : Fin (raw program).length =>
      (Ray.walk y 1).testBit (8+1+i.val))=raw program ∧ y<2^10 := by
  cases b with
  | none => decide +kernel
  | some a => cases a <;> decide +kernel

def clock : Clock where
  x := board v b
  d := coord v 71+8
  P := 2
  E := launch 0 b.toList
  H := (upper v b).returns (checks b).1
  B j := (coord v 71+8-inspect (left v-116) (2^(1+j))).toNat
  L j := by
    have h := interior (left v-116) (2^(1+j))
    have a := ahead v
    rw [show 2*2^j=2^(1+j) from (Nat.pow_add 2 1 j).symm,
      show coord v 71+8-↑(coord v 71+8-inspect (left v-116) (2^(1+j))).toNat=
        inspect (left v-116) (2^(1+j)) by omega]
    exact (wall v b).changed _

theorem loaded : (clock v b).Loaded program := by
  apply Eq.trans _ (checks b).2.2.2.1
  unfold Clock.table
  congr 1
  funext i
  rw [←(upper v b).run 1 (8+1+i.val)]
  change frame (board v b) 1 (coord v 71+8+1+↑i.val)=_
  exact congrArg (frame (board v b) 1)
    (show coord v 71+8+1+↑i.val=coord v 71+↑(8+1+i.val:Nat) by omega)

theorem taps :
    (clock v b).tap 1=coord v 76 ∧ (clock v b).tap 4=coord v 71 := by
  constructor
  · rw [(clock v b).locate ((upper v b).higher 5) 1 (checks b).2.2.1]
    unfold coord
    omega
  exact (clock v b).locate (upper v b) 4 (checks b).2.1

theorem blank (i : Int) (l : coord v 81≤i) : board v b i=false := by
  have e := upper v b (i-coord v 71).toNat
  rw [show coord v 71+↑(i-coord v 71).toNat=i by unfold coord at *;omega] at e
  rw [e]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (checks b).2.2.2.2
    (Nat.pow_le_pow_right (by decide) (by unfold coord at *;omega)))

def q := clock v (some true)

theorem band : Top (q v).x (coord v 57) 0xf50e1f := by
  have e := (top v (some true)).higher 49
  rw [show coord v 8+↑(49:Nat)=coord v 57 by unfold coord;omega,
    show fuel (some true)>>>49=0xf50e1f by decide +kernel] at e
  exact e

set_option maxRecDepth 4000 in
theorem cutoff : (q v).tap 9=coord v 57 := by
  apply (q v).locate (band v) 9
  change Ray.walk 0xf50e1f 1024=0xf50e1f ^^^ 1
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late.Swap
