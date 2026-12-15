import Rule30.CompassQueueFlareLate

/-! The first two symbols drive a physical OR. The zero, one and
two-symbol cases use the very same initial ray and western strip. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late
open Pulse (Word)
open Watched.Control.Motion.Vault (Ray.walk)
open ForwardLoom.Feed (Ready state)

def upper (w : Word) := Ray.walk 0x8ea (2*(launch 0 w%32))
def fuel (w : Word) := 2^59*upper w+0x5a55fb3c1cdcca4
def active (w : Word) := w[0]?.getD false || w[1]?.getD false

variable (w : Word)

theorem cropped : upper w=upper (w.take 2) := by
  match w with
  | [] => rfl
  | [a] => rfl
  | a::b::u =>
    rw [upper,upper,formula,formula]
    simp [body]
    congr 1 <;> omega

theorem payload (a b : Bool) (u : Word) :
    upper (a::b::u)=0x954 ^^^ (128*a.toNat+b.toNat) := by
  rw [cropped,show (a::b::u).take 2=[a,b] from rfl]
  cases a <;> cases b <;> decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem checked : check (finalWord (active w)) 483 (fuel w)=true := by
  unfold fuel
  rw [cropped]
  match w with
  | [] => decide +kernel
  | [a] => cases a <;> decide +kernel
  | a::b::v =>
    rw [show (a::b::v).take 2=[a,b] from rfl,
      show active (a::b::v)=active [a,b] from rfl]
    cases a <;> cases b <;> decide +kernel

def other (w : Word) := w[1]?.getD false

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem altered : check (finalWord (other w)) 385
    (after 483 98 (fuel w) ^^^ 2^157)=true := by
  unfold fuel
  rw [cropped]
  match w with
  | [] => decide +kernel
  | [a] => cases a <;> decide +kernel
  | a::b::v =>
    rw [show (a::b::v).take 2=[a,b] from rfl,
      show other (a::b::v)=other [a,b] from rfl]
    cases a <;> cases b <;> decide +kernel

def seed : Row := fun i =>
  if i<8 then bit (phase 483+(i-8)) else (fuel w).testBit (i-8).toNat

theorem supplied : Source (seed w) 483 (fuel w) := by
  constructor
  · intro i hi
    rw [seed,if_pos hi]
  intro i
  rw [seed,if_neg (by omega),show (8+↑i-8:Int).toNat=i by omega]

theorem ready : Ready (seed w) 483 (state (active w)) :=
  (supplied w).ready _ (checked w)

theorem exchange : Ready (Copy.flip (run (seed w) 98) 165) 385 (state (other w)) := by
  have h := (supplied w).advance (checked w) (by decide : 98≤483)
  exact (h.flip 157).ready _ (altered w)

theorem change (v : Word) (i : Nat) (h : fuel v=fuel w ^^^ 2^i) :
    Copy.flip (seed w) (8+↑i)=seed v := by
  funext j
  rw [Copy.flip]
  by_cases l : j<8
  · rw [if_neg (by omega),seed,seed,if_pos l,if_pos l]
  simp only [seed,if_neg l,h,Nat.testBit_xor,Nat.testBit_two_pow]
  split
  · rw [decide_eq_true (by omega),Bool.xor_true]
  rw [decide_eq_false (by omega),Bool.xor_false]

theorem firstFlip (u : Word) :
    Copy.flip (seed (false::u)) 74=seed (true::u) := by
  apply change _ _ 66
  cases u with
  | nil => decide +kernel
  | cons b v =>
    rw [fuel,fuel,payload,payload]
    cases b <;> decide +kernel

theorem secondFlip (a : Bool) (u : Word) :
    Copy.flip (seed (a::false::u)) 67=seed (a::true::u) := by
  apply change _ _ 59
  rw [fuel,fuel,payload,payload]
  cases a <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late
