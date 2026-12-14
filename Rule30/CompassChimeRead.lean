import Rule30.CompassChimeHeader

/-!
A separate decoder recovers the full register pair and payload.
It is never called by the return predicate.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Chime
open Gray (Words state)
open Pulse (Word)

def decode (k r : Nat) (y : Row) : Words × Word :=
  let x := Tally.crop r y
  let w := Tally.stored k 1 x
  let a := Odometer.first (fun i => x (-(r:Int)+i)) r
  let t := (r-a)/2
  (state (Odometer.first (fun n => decide (tick n w=t)) t),w)

theorem contained (n : Nat) (data : Word) {r : Nat} (h : radius n data≤r) :
    Tally.crop r ((device data).row n)=(device data).row n := by
  funext j
  unfold Tally.crop
  split
  · rfl
  unfold radius at h
  exact ((edge n data).2.2 _ (by omega)).symm

theorem index (n : Nat) (data : Word) :
    Odometer.first (fun m => decide (tick m data=tick n data)) (tick n data)=n := by
  have p : 0<(device data).P := (device data).e.positive _
  have a := Nat.le_mul_of_pos_left (phase n) p
  have b : n<phase n := by unfold phase;omega
  apply Tally.found (by unfold tick;omega) (by simp)
  intro i hi
  have g := monotone (Nat.le_of_lt hi)
  have z := Nat.mul_lt_mul_of_pos_left (show phase i<phase n by omega) p
  exact decide_eq_false (by unfold tick;omega)

theorem read (n : Nat) (data : Word) {r : Nat} (h : radius n data≤r) :
    decode data.length r ((device data).row n)=(state n,data) := by
  rw [decode,contained _ _ h,retained]
  unfold radius at h
  have f : Odometer.first (fun i => (device data).row n (-(r:Int)+i)) r=r-2*tick n data := by
    apply Tally.found (by omega)
    · rw [show -(r:Int)+↑(r-2*tick n data:Nat)= -2*(tick n data:Int) by omega]
      exact (edge n data).1
    intro i hi
    exact (edge n data).2.2 _ (.inl (by omega))
  rw [f,show (r-(r-2*tick n data))/2=tick n data by omega,index]

theorem width (n m : Nat) (data : Word) :
    radius (label n m) data=radius n data+2*(device data).elapsed n m := by
  have a := ((device data).reaches n m).2.1
  have v := Nat.mul_le_mul_left (device data).P a
  rw [radius,radius,tick,tick,Panel.elapsed,Nat.mul_sub]
  omega

end Rule30.Rotor.Front.Pair.Compass.Chime
