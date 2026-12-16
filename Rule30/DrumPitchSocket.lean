import Rule30.DrumPitchSocketWrite

/-! Two independent values in flight at once, with physical control at either end and NAND exposed at each later active visit. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open Penta

def machine (R N : Nat) (u : Data) (tail : Row) := row (calendar R N) (depth R) u tail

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

theorem overlap (R : Nat) (h : 2≤R) (N : Nat) (u : Data) (tail : Row) :
    let x := machine R N u tail
    let k := Pitch.width R+9
    let v := Pitch.receive R N 4
    let z := Pitch.receive R N k
    4<k ∧ k<v ∧ v<z ∧
    Tern.lamp x 4=front u ∧ Tern.lamp x k=rear u ∧
    Tern.pin x v=front u ∧ Tern.pin x z=rear u ∧
    delivered x 4 v=(!front u) ∧ delivered x 4 z=rear u ∧
    delivered x k v=front u ∧ delivered x k z=(!rear u) := by
  have a := Socket.exact R h N u tail 0 (startup R N).1
  have b := Socket.exact R h N u tail 1 (startup R N).2.2.1
  have c := crossed R h N u tail 0 1 (startup R N).1 (by rw [secondBlock];omega)
    (by rw [(startup R N).2.1,(startup R N).2.2.2];decide)
  have d := crossed R h N u tail 1 0 (startup R N).2.2.1 (by rw [firstBlock];omega)
    (by rw [(startup R N).2.1,(startup R N).2.2.2];decide)
  have f := sent R h N u tail 0
  have g := sent R h N u tail 1
  rw [firstBlock,(both ..).1] at f
  rw [secondBlock,(both ..).2] at g
  dsimp only at a b c d ⊢
  rw [firstBlock,f] at a
  rw [secondBlock,g] at b
  rw [firstBlock,secondBlock,b.1] at c
  rw [firstBlock,secondBlock,a.1] at d
  refine ⟨by omega,?_,?_,f,g,a.1,b.1,a.2,c,d,b.2⟩
  · have l := Nat.mul_le_mul_left (Pitch.width R) (show 4≤4+N by omega)
    have t : 40≤Pitch.width R := by unfold Pitch.width;omega
    unfold Pitch.receive
    omega
  unfold Pitch.receive
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by unfold Pitch.width;omega)

theorem noEarlyRelease (R : Nat) (h : 2≤R) (N : Nat) (u : Data) (tail : Row)
    (j i : Nat) (lo : 1<j) (hi : j<secondDate R N) (s : j≠firstDate N) (l : i<Pitch.width R) :
    let x := machine R N u tail
    let k := Pitch.width R*j+i
    Tern.pin x k=false ∧
    ((i%5=2 ∨ i%5=4) → Tern.lamp x k=false) := by
  have a := earlyQuiet R N j lo s hi
  have t := pinTrace (calendar R N) (depth R) u tail j i (by rw [size R h];exact l)
  have z := columns (calendar R N) (depth R) u tail j (i/5) (by unfold depth Pitch.width at *;omega)
  rw [expected,a] at t z
  dsimp only
  rw [← size R h]
  refine ⟨t.trans (by simp),?_⟩
  rintro (e|e)
  · rw [show i=5*(i/5)+2 by omega];exact z.1
  rw [show i=5*(i/5)+4 by omega];simpa using z.2


end Rule30.DrumPitch.Carry.Duplex.Socket
