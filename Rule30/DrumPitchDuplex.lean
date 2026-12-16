import Rule30.DrumPitchDuplexAddress

/-! Two independent values are emitted before either arrives. The first two lamp edits are independently addressable. The physical packet code differs from the active-carry Pitch representation. -/
namespace Rule30.DrumPitch.Carry.Duplex
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open Penta

theorem both (R N : Nat) (u : Data) :
    expected (calendar R N) 0 u=front u ∧ expected (calendar R N) 1 u=rear u := by
  rw [expected,expected,(startup R N).1,(startup R N).2.1,(startup R N).2.2.1,
    (startup R N).2.2.2]
  exact (show ∀v : Data,(true && front (turn false v))=front v ∧
    (true && front (turn true v))=rear v by decide +kernel) u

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
  have a := Duplex.exact R h N u tail 0 (startup R N).1
  have b := Duplex.exact R h N u tail 1 (startup R N).2.2.1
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
    (j i : Nat) (lo : 1<j) (hi : j<secondDate R N) (s : j≠firstDate N) (l : i<15*R) :
    let x := machine R N u tail
    let k := Pitch.width R*j+i
    Tern.pin x k=false ∧
    ((i%5=2 ∨ i%5=4) → Tern.lamp x k=false) := by
  have a := earlyQuiet R N j lo s hi
  have t := pins (calendar R N) (depth R) u tail j i (by unfold depth;omega)
  have z := emits (calendar R N) (depth R) u tail j (i/5) (by unfold depth;omega)
  rw [expected,a] at t z
  dsimp only
  rw [← size R h]
  refine ⟨t.trans (by simp),?_⟩
  rintro (e|e)
  · rw [show i=5*(i/5)+2 by omega];exact z.1
  rw [show i=5*(i/5)+4 by omega];exact z.2

end Rule30.DrumPitch.Carry.Duplex
