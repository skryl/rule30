import Rule30.PentaEqualDates
import Rule30.TideCursorLane

/-! A single receiver for all four canonical inputs.
The translated raw source occupies exactly 38 reserved cells. -/
namespace Rule30.Penta.Equal
open Rotor.Front.Pair.Compass
open Queue.Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)
open HiddenTile.Ivy.Fifo (Word line)
open Bridge (q stepSize)
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 300000
variable {x y : Bool}
open Queue.Flare
open Rule30.TideKernel

def whenAt (x y : Bool) := if x || y then epoch x y 2 else 216
def whereAt (x y : Bool) := if x || y then epoch x y 2+17 else 244
def data (x y : Bool) : Row := fun i => raw x y (i-36)
def row (x y : Bool) := Tidepool.install 145708 (data x y)
def shift := Tidepool.start 145708+36

theorem openAt : Tidepool.Opens 145708 := by unfold Tidepool.Opens;decide

theorem geometry : Tidepool.start 145708=4662922 ∧ shift=4662958 ∧
    Pin.shift 145708 6=4662914 ∧ Pin.due 145708=9471545 := by decide +kernel

theorem recovery (x y : Bool) :
    Tidepool.Recovery 145708 (whenAt x y) (Cursor.skip (whenAt x y)) (whereAt x y) := by
  constructor
  · exact openAt
  all_goals cases x <;> cases y <;> decide +kernel

theorem literal (x y : Bool) (i : Nat) :
    row x y (4662922+↑i)=(bits x y).testBit i := by
  rw [row,←geometry.1,Tidepool.literal _ _ _ (by omega),data,
    show (↑i:Int)-36= -36+↑i by omega,cropped]

theorem shared (x y b c : Bool) (j : Int) (l : j<4662922 ∨ 4662959<j) :
    row x y j=row b c j := by
  rcases l with z|z
  · exact Tidepool.common _ _ _ _ (by rw [geometry.1];omega)
  have u : 4662922+(↑(j-4662922).toNat:Int)=j := by omega
  have f (d e : Bool) : (bits d e).testBit (j-4662922).toNat=false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show bits d e<2^38 by
      cases d <;> cases e <;> decide) (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [←u,literal,literal,f,f]

theorem retained (x y : Bool) (u : Nat) (j : Int) (p : -36≤j-↑u) :
    run (row x y) u (j+shift)=run (raw x y) u j := by
  have g := Tidepool.preserved (data x y) openAt u (j+44) (by omega)
  rw [show j+44+Pin.shift 145708 6=j+shift by unfold Pin.shift shift Tidepool.start;omega] at g
  rw [row,g]
  have e : ∀k : Int,-36≤k → Tidepool.input (data x y) (k+44)=raw x y k := by
    intro k h
    rw [Tidepool.input,if_neg (by omega),if_neg (by omega),data,show k+44-8-36=k by omega]
  clear g
  induction u generalizing j with
  | zero => rw [run,run,e j (by omega)]
  | succ u ih =>
    rw [run,run,Rule30.step,Rule30.step,
      show j+44-1=j-1+44 by omega,show j+44+1=j+1+44 by omega,
      ih (j-1) (by omega),ih j (by omega),ih (j+1) (by omega)]

theorem heads (x y : Bool) (i : Fin 3) (h : tape x y i.val≠[]) :
    run (row x y) (epoch x y i.val) (position x y i.val+shift)=(tape x y i.val).head?.getD false := by
  rw [retained]
  · exact sample x y i h
  have : dist i.val≤36 := (show ∀j : Fin 3,dist j.val≤36 by decide) i
  unfold position;omega

theorem writes (x y : Bool) (j : Fin 2) :
    run (row x y) (8*Veil.due 2 (2+j.val) 1)
      (-↑(dist (2+j.val))+↑(8*Veil.due 2 (2+j.val) 1)+shift)=key x y (2+j.val) := by
  rw [retained]
  · exact cost x y j
  have : dist (2+j.val)≤36 := (show ∀i : Fin 2,dist (2+i.val)≤36 by decide) j
  omega

theorem point (h : (x || y)=true) :
    (↑(whereAt x y):Int)+Pin.shift 145708 6=position x y 2+shift := by
  rw [whereAt,if_pos h,position,show dist 2=27 by decide,geometry.2.1,geometry.2.2.1]
  omega

theorem generated (h : (x || y)=true) :
    run (row x y) (epoch x y 2) (position x y 2+shift)=true := by
  rw [retained _ _ _ _ (by unfold position;rw [show dist 2=27 by decide];omega),high h]

theorem lane (x y : Bool) :
    Match.Tide.Lane (Tidepool.input (data x y)) (bits x y <<< 2) := by
  intro i
  refine Tidepool.tape (n:=i+1) ?_ i (by omega)
  intro j _
  rw [data,show (↑j:Int)-36= -36+↑j by omega]
  exact cropped x y j

end Rule30.Penta.Equal
