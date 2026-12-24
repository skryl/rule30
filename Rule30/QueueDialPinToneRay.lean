import Rule30.QueueDialPinToneCycle

/-! Only one raw bit is consulted for an alarm. In the continuing case a second bit on the same moving ray gives the data. No input-dependent polarity correction is made at either site. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin.Tone
open Pulse (Word)
open Ruler (frame)
open Fast (Clock)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def lead (j : Nat) := 2^j*(4-2*shift j)

theorem near (j : Nat) : lead j≤unit j := by
  rw [lead,unit,Nat.pow_succ]
  apply Nat.mul_le_mul_left
  unfold shift
  split <;> decide

theorem adjust (j : Nat) (v : Word) : beginAt j v+lead j=focus j v := by
  rw [beginAt,unit,Nat.pow_succ,Nat.mul_assoc,lead,←Nat.mul_add,focus]
  congr 1
  have h := twice v
  unfold shift
  split <;> omega

def raw (x : Row) (t j : Nat) := run x t (↑t+clock.tap (j+2))

theorem orbit {w : Word} {j t k : Nat} (z : body w+t=unit j*k) :
    raw (seed w) t j=eye j k := by
  rw [raw,eye,←z,Ruler.add,Int.add_comm (t:Int)]
  rfl

theorem early {w v : Word} {j t : Nat} (z : body w+(t+lead j)=focus j v) :
    body w+t=beginAt j v := by
  rw [←Nat.add_assoc,←adjust] at z
  exact Nat.add_right_cancel z

theorem alarm {w v : Word} {j t : Nat} (z : body w+(t+lead j)=focus j v) :
    raw (seed w) t j=true ↔ v=[] := by
  rw [orbit (early z)]
  exact alert j v

theorem data {w v : Word} {j t : Nat} {b : Bool}
    (z : body w+(t+lead j)=focus j (b::v)) :
    raw (seed w) (t+unit j) j=b := by
  have h := early z
  rw [beginAt] at h
  have q : body w+(t+unit j)=unit j*(shift j+body (b::v)/2+1) := by
    rw [Nat.mul_succ,←Nat.add_assoc,h]
  rw [orbit q,head]

def readAt (x : Row) (t j : Nat) : Option Bool :=
  if raw x t j then none else some (raw x (t+unit j) j)

theorem same {w v : Word} {j t : Nat} (z : body w+(t+lead j)=focus j v) :
    readAt (seed w) t j=sample (seed w) (t+lead j) j := by
  rw [physical z,readAt]
  cases v with
  | nil => rw [if_pos ((alarm z).mpr rfl)];rfl
  | cons b v => rw [if_neg (fun h => List.cons_ne_nil _ _ ((alarm z).mp h)),data z];rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin.Tone
