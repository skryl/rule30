import Rule30.TrackReturnSearch

/-! Return to the same value at a single shared age relative to launch.
The canonical probes themselves occur at different ages. -/
namespace Rule30.TrackReturn
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal hiding start
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track hiding address
open TrackBeacon (Word tip queue)
set_option Elab.async false
set_option maxRecDepth 5500
open TrackSync (Good payload table size index address pin start duration)


open TrackSync (words constant)
variable {h : Nat} (v : Batch h) (b : Bool) (m : Nat)

def floorTime (h m : Nat) := 2^(pin h+1)*(2^157+m)

def Batch.wait := offset h+floorTime h m-v.epoch false

private theorem sizes (b : Bool) : Queue.body (words b)+2<2^159 := by
  cases b <;> decide +kernel

theorem above (h : Nat) : constant h b < floorTime h m := by
  have z := Nat.mul_lt_mul_of_pos_left (sizes b) (Nat.two_pow_pos (address h))
  rw [constant]
  apply Nat.lt_of_lt_of_le z
  rw [floorTime,pin,Nat.mul_add,show 2^(address h+1+1)*2^157=2^address h*2^159 by
    rw [←Nat.pow_add,←Nat.pow_add]]
  exact Nat.le_add_right _ _

theorem Batch.total :
    v.epoch b+duration h (v.word b)=constant h b := by
  have z := (v.allowed b).total
  rw [Queue.formula] at z
  rw [constant,show Queue.body (words b)+2=Queue.body (words b)+1+1 by omega,Nat.mul_succ]
  exact z

theorem Batch.before : duration h (v.word b)<v.wait m := by
  have z := v.total b
  have t : v.epoch false ≤ v.epoch b := by
    cases b
    · exact Nat.le_refl _
    rw [v.step];exact Nat.le_add_right _ _
  have a := above b m h
  unfold wait;omega

theorem Batch.dates :
    v.epoch false+v.wait m=offset h+floorTime h m ∧
    v.epoch true+v.wait m=offset h+jump h+floorTime h m := by
  have g := v.before false m
  rw [v.step];unfold wait at *;omega

theorem Batch.after :
    origin.row (v.epoch b+v.wait m) (origin.tap (pin h))=b := by
  cases b
  · rw [(v.dates m).1,floorTime,origin.periodic _ _ _ _ (origin.decrease _)]
    exact (ready h).2.1
  rw [(v.dates m).2,floorTime,origin.periodic _ _ _ _ (origin.decrease _)]
  exact (ready h).2.2

theorem Batch.probe :
    origin.row (v.epoch b+duration h (v.word b)) (origin.tap (pin h))=b := by
  have z := (v.allowed b).total
  change v.epoch b+duration h (v.word b)=_ at z
  rw [z]
  have f := TrackSync.readWords origin 1 (address h) (by decide) b (zero h)
  rw [Nat.one_mul] at f;exact f

theorem parity (h m : Nat) : (offset h+floorTime h m)%2=1 := by
  have g : 2∣2^pin h := by rw [pin,Nat.pow_succ];exact Nat.dvd_mul_left _ _
  have l : 2∣jump h := by
    rw [jump,bit,Nat.pow_succ];exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _
  have w : 2∣floorTime h m := by
    rw [floorTime,Nat.pow_succ];exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _
  have x := Nat.dvd_mul_left_of_dvd l (test h)
  rw [offset,shift];split <;> omega

theorem Batch.even : v.wait m%2=0 := by
  have e := (v.dates m).1
  have f := parity h m
  have s := Queue.twice (Weave.input (v.word false))
  rw [epoch,start,Queue.formula,Nat.pow_zero,Nat.one_mul] at e
  omega

theorem Batch.never (r : Nat) :
    v.wait m≠duration h (v.word b)+2^(pin h+1)*r := by
  have t := v.even m
  have y : duration h (v.word b)%2=1 := (v.allowed b).odd
  have z : 2∣2^(pin h+1)*r := by
    rw [Nat.pow_succ];exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _
  omega

end Rule30.TrackReturn
