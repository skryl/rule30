import Rule30.DrumPitchDuplexCalendar

/-! The prescribed first two transmissions and every later selected lamp have the exact Pitch affine date. Values recur on two lanes. -/
namespace Rule30.DrumPitch.Carry.Duplex
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open Penta

def machine (R N : Nat) (u : Data) (tail : Row) := row (calendar R N) (depth R) u tail

theorem groupBound (R : Nat) (h : 2≤R) (r : Bool) : sampleGroup r≤depth R := by
  unfold sampleGroup depth;split <;> omega

theorem bookedAt (R N j : Nat) (h : 2≤R) :
    booked R N j=issue (depth R) j (sampleGroup (lane (calendar R N) j)) := by
  rw [booked,Pitch.issued,issue,due,size R h]
  cases lane (calendar R N) j <;> rfl

theorem receivedAt (R : Nat) (h : 2≤R) (N k : Nat) :
    Pitch.receive R N k=due (depth R) (k+N) := by
  rw [Pitch.receive,due,size R h]

theorem sent (R : Nat) (h : 2≤R) (N : Nat) (u : Data) (tail : Row) (j : Nat) :
    Tern.lamp (machine R N u tail) (booked R N j)=expected (calendar R N) j u := by
  rw [bookedAt R N j h]
  exact (emits _ _ _ _ _ _ (groupBound R h _)).2

theorem exact (R : Nat) (h : 2≤R) (N : Nat) (u : Data) (tail : Row) (j : Nat)
    (e : active (mode (calendar R N) j)=true) :
    let x := machine R N u tail
    let k := booked R N j
    let v := Pitch.receive R N k
    Tern.pin x v=Tern.lamp x k ∧ delivered x k v=(!Tern.lamp x k) := by
  have t := target R N j h
  dsimp only
  rw [receivedAt R h]
  have z := transfer (calendar R N) (depth R) u tail j _ _ (groupBound R h (lane (calendar R N) j)) e t.1 t.2.1 t.2.2.symm
  rw [← bookedAt R N j h] at z
  exact z

theorem crossed (R : Nat) (h : 2≤R) (N : Nat) (u : Data) (tail : Row) (j v : Nat)
    (e : active (mode (calendar R N) j)=true)
    (t : j<booked R N v+N) (s : lane (calendar R N) j≠lane (calendar R N) v) :
    let x := machine R N u tail
    delivered x (booked R N j) (Pitch.receive R N (booked R N v))=
      Tern.pin x (Pitch.receive R N (booked R N v)) := by
  have z := persistent (calendar R N) (depth R) u tail j _ _ (groupBound R h (lane (calendar R N) j)) e t
  have a := (target R N v h).2.2
  dsimp only at z ⊢
  rw [← bookedAt R N j h,a,decide_eq_false s] at z
  rw [receivedAt R h]
  simpa [machine] using z

theorem firstBlock (R N : Nat) : booked R N 0=4 := by
  rw [booked,Pitch.issued,(startup R N).2.1,Nat.mul_zero,Nat.zero_add];rfl

theorem secondBlock (R N : Nat) : booked R N 1=Pitch.width R+9 := by
  rw [booked,Pitch.issued,(startup R N).2.2.2,Nat.mul_one];rfl

end Rule30.DrumPitch.Carry.Duplex
