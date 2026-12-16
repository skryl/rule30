import Rule30.DrumPitchDuplexSample

/-! Every later pin on the selected lane reverses. Every later pin on the other lane and every quiet pin stays unchanged. -/
namespace Rule30.DrumPitch.Carry.Duplex
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open Penta

def delivered (x : Row) (m v : Nat) :=
  run (Tern.invert x m) (39*v-(39*m+8)) (site v)

theorem dates (n j k d : Nat) (l : k≤n) :
    let m := issue n j k
    let z := 5*(n-k)+5+due n d
    let v := due n (j+1+d)
    m+1+z=v ∧ 31+39*z=39*v-(39*m+8) := by
  dsimp only
  unfold issue due
  rw [Nat.mul_add (blocks n) (j+1) d,Nat.mul_succ (blocks n) j]
  unfold blocks
  omega

theorem expectedFlip (p : Policy) (j v : Nat) (u : Data) :
    expected p v (reverseAt (lane p j) u)=
      xor (expected p v u) (active (mode p v) && decide (lane p j=lane p v)) := by
  rw [expected,effect,expected]
  cases active (mode p v) <;> simp

theorem persistent (p : Policy) (n : Nat) (u : Data) (tail : Row) (j k v : Nat)
    (l : k≤n) (e : active (mode p j)=true) (h : j<v) :
    let x := row p n u tail
    delivered x (issue n j k) (due n v)=
      xor (Tern.pin x (due n v)) (active (mode p v) && decide (lane p j=lane p v)) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have a := (((epoch p n u tail j).trial l e).later d).arrival
  rw [← stage_add,← stepBy_add,afterVeto] at a
  have t := dates n j k d l
  unfold issue at t
  rw [t.1,t.2,expectedFlip] at a
  dsimp only
  rw [arrival]
  exact a

theorem transfer (p : Policy) (n : Nat) (u : Data) (tail : Row) (j k v : Nat)
    (l : k≤n) (e : active (mode p j)=true) (h : j<v)
    (f : active (mode p v)=true) (s : lane p j=lane p v) :
    let x := row p n u tail
    let m := issue n j k
    let d := due n v
    Tern.pin x d=Tern.lamp x m ∧ delivered x m d=(!Tern.lamp x m) := by
  dsimp only
  rw [persistent p n u tail j k v l e h,arrival,(emits p n u tail j k l).2,
      expected,expected,e,f,s]
  simp

end Rule30.DrumPitch.Carry.Duplex
