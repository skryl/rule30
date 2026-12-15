import Rule30.CompassQueueFlareLateBoard

/-! A two-tick header for a literal one rule and a marked empty rule.
Bits seven and zero of the data field select complete Queue taps. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late
open Pulse (Word)
open ForwardLoom.Switch (Tape)
open Fast (Top Clock raw)
open Watched.Control.Motion.Vault (Ray.walk)
open Ruler (frame)

def program : CTS.Program where
  size := 2
  positive := by decide
  rules i := if i.val=0 then [true] else []

def target : Plan.Target where
  prog := program
  mark := ⟨1,by decide⟩
  width := 2
  expands := by decide
  fits := by
    intro i
    change (if i.val=0 then [true] else []).length≤2
    split <;> decide

variable (v : Tape) (w : Word)

theorem top : Top (board v w) (coord v 67) (upper w) := by
  intro i
  change run (board v w) 0 (coord v 67+↑i)=_
  rw [show coord v 67+↑i=coord v (67+↑i) by unfold coord;omega,
    prelude v w (by decide) _ (by omega)]
  have e := (supplied w).high.higher 59 i
  rw [fuel,Nat.shiftRight_eq_div_pow,
    Nat.mul_add_div (by decide : 0<2^59),
    show 0x5a55fb3c1cdcca4/2^59=0 from rfl,Nat.add_zero] at e
  exact e

set_option maxRecDepth 8000 in
private theorem checks :
    let y := upper w
    Ray.walk y 2>>>9=y>>>9 ∧ Ray.walk y 32=y ^^^ 1 ∧
    Ray.walk (y>>>7) 4=(y>>>7) ^^^ 1 ∧
    (List.ofFn fun i : Fin (raw program).length =>
      (Ray.walk y 1).testBit (9+1+i.val))=raw program ∧ y<2^12 := by
  rw [cropped]
  match w with
  | [] => decide +kernel
  | [a] => cases a <;> decide +kernel
  | a::b::u =>
    rw [show (a::b::u).take 2=[a,b] from rfl]
    cases a <;> cases b <;> decide +kernel

def clock : Clock where
  x := board v w
  d := coord v 67+9
  P := 2
  E := launch 0 w
  H := (top v w).returns (checks w).1
  B j := (coord v 67+9-inspect (left v-116) (2^(1+j))).toNat
  L j := by
    have h := interior (left v-116) (2^(1+j))
    have ahead : left v≤coord v 67 := by unfold left coord;omega
    rw [show 2*2^j=2^(1+j) from (Nat.pow_add 2 1 j).symm,
      show coord v 67+9-↑(coord v 67+9-inspect (left v-116) (2^(1+j))).toNat=
        inspect (left v-116) (2^(1+j)) by omega]
    exact (wall v w).changed _

theorem loaded : (clock v w).Loaded program := by
  apply Eq.trans _ (checks w).2.2.2.1
  unfold Clock.table
  congr 1
  funext i
  rw [←(top v w).run 1 (9+1+i.val)]
  change frame (board v w) 1 (coord v 67+9+1+↑i.val)=_
  exact congrArg (frame (board v w) 1) (show coord v 67+9+1+↑i.val=coord v 67+↑(9+1+i.val:Nat) by omega)

theorem taps :
    (clock v w).tap 1=coord v 74 ∧ (clock v w).tap 4=coord v 67 := by
  constructor
  · rw [(clock v w).locate ((top v w).higher 7) 1 (checks w).2.2.1]
    unfold coord
    omega
  exact (clock v w).locate (top v w) 4 (checks w).2.1

theorem pins (a b : Bool) (u : Word) :
    let q := clock v (a::b::u)
    q.x (q.tap 1)=a ∧ q.x (q.tap 4)=b := by
  dsimp only
  rw [(taps _ _).1,(taps _ _).2]
  dsimp only [clock]
  have l := top v (a::b::u) 7
  have r := top v (a::b::u) 0
  rw [payload,show coord v 67+↑(7:Nat)=coord v 74 by unfold coord;omega] at l
  rw [payload,Int.natCast_zero,Int.add_zero] at r
  rw [l,r]
  cases a <;> cases b <;> decide +kernel

theorem blank (i : Int) (l : coord v 79≤i) : board v w i=false := by
  have e := top v w (i-coord v 67).toNat
  rw [show coord v 67+↑(i-coord v 67).toNat=i by unfold coord at *;omega] at e
  rw [e]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (checks w).2.2.2.2
    (Nat.pow_le_pow_right (by decide) (by unfold coord at *;omega)))

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late
