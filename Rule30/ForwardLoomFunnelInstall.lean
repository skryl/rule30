import Rule30.ForwardLoomFunnelGrowth
import Rule30.ForwardLoomFunnelSignal
import Rule30.ForwardLoomFunnelTune

/-! Install from a fixed template for the length. The only
ages drawn from the input are contributions to the initial
launch rank. No source trajectory is queried. -/
namespace Rule30.ForwardLoom.Funnel
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)

def limitAge (m : Nat) := launch (3*(size m+1)) packet
def floorAge (m : Nat) := limitAge m-2^index m
def period (m : Nat) := limitAge m-baseAge m true
def calibration (m : Nat) := Tune.bias (floorAge m) (index m)
def spec (m : Nat) (v : Bool) : Bridge :=
  ⟨period m,index m+9,calibration m+baseAge m v⟩

variable (xs : Word) (m : Nat) (v : Bool)

def board := (spec xs.length v).initial (shift xs)
def contact := (spec xs.length true).wait (shift xs)
def place := (spec m true).pivot
def failure := (spec xs.length true).arrival (shift xs)+1

theorem small : launch 0 (words xs v)<limitAge xs.length := by
  have g := (Rotor.Front.Pair.Compass.Queue.range 0 (words xs v)).2
  rw [limit,length,Nat.zero_add] at g
  rw [limitAge,formula _ packet,Nat.mul_succ,show body packet=54 from rfl]
  have a := Nat.pow_le_pow_right (by decide : 0<2) (show 3*size xs.length≤3*(size xs.length+1) by omega)
  have b := Nat.two_pow_pos (3*(size xs.length+1))
  omega

theorem slim : baseAge m true<limitAge m := by
  have e := small (List.replicate m false) true
  rw [List.length_replicate] at e
  exact e

theorem fits : shift xs<(spec xs.length v).horizon := by
  change shift xs<period xs.length
  have e := small xs true
  rw [age] at e
  unfold period
  omega

def reader := (spec xs.length v).clock (Nat.le_of_lt (fits xs v)) (launch 0 (words xs v))

theorem loaded : (reader xs v).Loaded program := by
  change ((spec xs.length v).clock _ (launch 0 (words xs v))).table 5
    ((spec xs.length v).initial (shift xs))=[true,true,true,true,true]
  rw [Bridge.table]
  exact raw

theorem offset :
    (spec m v).phase+(spec m v).horizon=
      calibration m+floorAge m+(if v then 2^index m else 0) := by
  have e := contribution m
  have h := slim m
  change calibration m+baseAge m v+period m=_
  unfold period floorAge
  cases v <;> simp only [if_true,if_false,Bool.false_eq_true] <;> omega

theorem literal : run (board xs v) (contact xs) (place xs.length)=v := by
  change (spec xs.length v).released (shift xs) (spec xs.length v).pivot=_
  rw [Bridge.view _ (Nat.le_of_lt (fits xs v)),Bridge.received,offset]
  exact Tune.contact _ _ v

theorem position : (reader xs v).tap (3*(size xs.length+1)+4)+↑(contact xs)=place xs.length := by
  have e := Nat.le_of_lt (fits xs v)
  have h := (spec xs.length v).location e (launch 0 (words xs v))
  rw [show 3*(size xs.length+1)+4=(spec xs.length v).address by
    change _=index xs.length+9
    unfold size index
    omega]
  rw [reader,h]
  change (spec xs.length v).pin (shift xs)+↑((spec xs.length v).wait (shift xs))=
    (spec xs.length v).pivot
  have a : cadence*shift xs≤(spec xs.length v).ticks := Nat.mul_le_mul_left _ e
  unfold Bridge.pin Bridge.wait Bridge.pivot line
  omega

end Rule30.ForwardLoom.Funnel
