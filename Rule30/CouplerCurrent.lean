import Rule30.CouplerSurgeArmed
import Rule30.QueueVetoFuseLineRelay
import Rule30.CompassQueueFlareFocusOrigin

/-! A clock with the raw eight-appendant header and a single low
pin against the Flare exterior. The pin does not depend on any
future command number, elapsed date or command value. -/
namespace Rule30.Coupler.Current
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding bit
open Queue (launch)
open Queue.Fast (Clock raw)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live pulse First)
open Return (prog)
open Beacon (Fires)
open Surge (mark scale rank)
set_option maxHeartbeats 410000
set_option maxRecDepth 6200
set_option Elab.async false

variable (P : Word)

def ref := Queue.Flare.Focus.rawOrigin (raw (prog P))
def yard : Row := fun i =>
  if i< -1 then bit (66+(i+1)) else if i= -1 then false else (ref P).x i

theorem openPin : live (yard P) (-1) := by
  constructor
  · intro i h
    rw [yard,if_pos h,show i-(-1)=i+1 by omega]
  rfl

theorem header (i : Int) (h : 0≤i) : yard P i=(ref P).x i := by
  rw [yard,if_neg (by omega),if_neg (by omega)]

def clock : Clock where
  x := yard P
  d := 0
  P := (ref P).P
  E := 0
  H := by
    intro i l
    rw [Ruler.same (header P) _ i l,header _ _ l]
    exact (ref P).H i l
  B j := (-Queue.Flare.inspect (-20) (2^(Queue.Flare.Focus.orderOf (raw (prog P))+j))).toNat
  L j := by
    have h : Base (yard P) (-20) 47 := by
      intro i hi
      rw [(openPin P).1 _ (by omega)]
      congr 1;omega
    have l := Queue.Flare.interior (-20) (2^(Queue.Flare.Focus.orderOf (raw (prog P))+j))
    rw [ref,Queue.Flare.Focus.power,←Nat.pow_add,
      show (0:Int)-↑(-Queue.Flare.inspect (-20) (2^(Queue.Flare.Focus.orderOf (raw (prog P))+j))).toNat=
        Queue.Flare.inspect (-20) (2^(Queue.Flare.Focus.orderOf (raw (prog P))+j)) by omega]
    exact h.changed _

theorem loaded : (clock P).Loaded (prog P) := by
  apply Eq.trans _ (Queue.Flare.Focus.literal (prog P))
  unfold Clock.table
  apply congrArg List.ofFn
  funext i
  exact Ruler.same (header P) _ _ (by change (0:Int)≤0+1+_;omega)

theorem far (j : Nat) : (clock P).tap j+↑j<0 := by
  induction j with
  | zero =>
    have v := ((clock P).change 0).1
    have z : (clock P).tap 0<0 := by
      apply Classical.byContradiction
      intro a
      exact v ((clock P).fixed _ _ (Int.le_of_not_gt a))
    omega
  | succ j ih => have h := (clock P).decrease j;omega

theorem slope (j r : Nat) : (clock P).tap (j+r)+↑r≤(clock P).tap j := by
  induction r with
  | zero => simp
  | succ r ih => have h := (clock P).decrease (j+r);rw [←Nat.add_assoc];omega

end Rule30.Coupler.Current
