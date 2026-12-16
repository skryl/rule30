import Rule30.DrumPitchDuplexTrial
import Rule30.PentaPitchAddress

/-! A fixed ultimately periodic script hits both affine destination classes. Its first two reads occur only at the requested destination slots. -/
namespace Rule30.DrumPitch.Carry.Duplex
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open Penta

def firstDate (N : Nat) := 4+N
def secondDate (R N : Nat) := Pitch.width R+9+N
def depth (R : Nat) := 4*R-2

def calendar (R N : Nat) : Policy := fun j =>
  if j=1 then (true,true)
  else if j=firstDate N then (true,false)
  else if j<secondDate R N then (false,false)
  else (decide (j%20=firstDate N%20 ∨ j%20=secondDate R N%20),
    decide (j%20=secondDate R N%20))

def offset (r : Bool) := if r then 9 else 4
def sampleGroup (r : Bool) := if r then 1 else 0

def booked (R N j : Nat) := Pitch.issued R j (offset (lane (calendar R N) j))

theorem size (R : Nat) (h : 2≤R) : blocks (depth R)=Pitch.width R := by
  unfold blocks depth Pitch.width;omega

theorem startup (R N : Nat) :
    active (mode (calendar R N) 0)=true ∧ lane (calendar R N) 0=false ∧
    active (mode (calendar R N) 1)=true ∧ lane (calendar R N) 1=true := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem firstSlot (R N : Nat) : calendar R N (firstDate N)=(true,false) := by
  rw [calendar,if_neg (by unfold firstDate;omega),if_pos rfl]

theorem secondSlot (R N : Nat) : calendar R N (secondDate R N)=(true,true) := by
  have h : firstDate N<secondDate R N := by unfold firstDate secondDate;omega
  rw [calendar,if_neg (by unfold secondDate;omega),if_neg (by omega),if_neg (by omega)]
  simp

theorem earlyQuiet (R N j : Nat) (l : 1<j) (e : j≠firstDate N) (v : j<secondDate R N) :
    active (mode (calendar R N) j)=false := by
  simp only [mode,calendar,if_neg (show j≠0 by omega),if_neg (show j≠1 by omega),if_neg e,if_pos v]
  rfl

theorem cycle (R N j : Nat) (l : secondDate R N≤j) : calendar R N (j+20)=calendar R N j := by
  have h : firstDate N<secondDate R N := by unfold firstDate secondDate;omega
  have z : 1<firstDate N := by unfold firstDate;omega
  simp only [calendar,if_neg (show j+20≠1 by omega),if_neg (show j≠1 by omega),
    if_neg (show j+20≠firstDate N by omega),if_neg (show j≠firstDate N by omega),
    if_neg (show ¬j+20<secondDate R N by omega),if_neg (show ¬j<secondDate R N by omega),
    show (j+20)%20=j%20 by omega]

theorem stock (R N : Nat) (u : Data) (tail : Row) :
    Rotor.Front.Pulse.eventuallyRepeats (row (calendar R N) (depth R) u tail) :=
  periodic _ _ _ _ (secondDate R N) 20 (by unfold secondDate;omega) (by decide) (cycle R N)

theorem reduce (R j h N : Nat) : (Pitch.issued R j h+N)%20=(h+N)%20 := by
  rw [Pitch.issued,Pitch.width,Nat.mul_assoc,Nat.add_assoc,Nat.mul_add_mod]

theorem target (R N j : Nat) (h : 2≤R) :
    let p := calendar R N
    let d := booked R N j+N
    j<d ∧ active (mode p d)=true ∧ lane p d=lane p j := by
  have before : j<booked R N j+N := by
    have a := Nat.le_mul_of_pos_left j (show 0<Pitch.width R by unfold Pitch.width;omega)
    unfold booked Pitch.issued offset
    split <;> omega
  have choice : calendar R N (booked R N j+N)=(true,lane (calendar R N) j) := by
    by_cases a : j=0
    · subst j
      rw [booked,Pitch.issued,(startup R N).2.1,offset,Nat.mul_zero,Nat.zero_add]
      exact firstSlot R N
    by_cases b : j=1
    · subst j
      rw [booked,Pitch.issued,(startup R N).2.2.2,offset,Nat.mul_one]
      exact secondSlot R N
    have v : secondDate R N≤booked R N j+N := by
      have l := Nat.mul_le_mul_left (Pitch.width R) (show 2≤j by omega)
      have z : 40≤Pitch.width R := by unfold Pitch.width;omega
      unfold booked Pitch.issued secondDate
      omega
    have l : firstDate N<secondDate R N := by unfold firstDate secondDate;omega
    have w : (secondDate R N)%20=(9+N)%20 := by unfold secondDate Pitch.width;omega
    have t : (firstDate N)%20≠(9+N)%20 := by unfold firstDate;omega
    rw [calendar,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    rw [booked,reduce,w]
    cases lane (calendar R N) j
    · unfold firstDate at t; simp [offset,firstDate,t]
    simp [offset]
  refine ⟨before,?_,?_⟩
  · rw [mode,if_neg (by omega),choice];rfl
  rw [lane,if_neg (by omega),choice]

end Rule30.DrumPitch.Carry.Duplex
