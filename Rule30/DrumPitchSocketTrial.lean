import Rule30.DrumPitchSocketStock

/-! A one-cell lamp change reverses all later active readings of its own lane. The other lane and the dark slots are undisturbed. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open Penta

theorem changed (x : Row) (k : Nat) :
    toggle (run (Tern.frame x k) 8) (-1)=DrumMirror.Rail.shift (Tern.invert x k) (18*(k:Int)) := by
  funext i
  unfold Tern.frame
  rw [toggle,Recurrent.translate,← run_add,DrumMirror.Rail.shift,Tern.invert,toggle]
  split <;> split <;> first | rfl | omega

theorem afterVeto (x : Row) (k d : Nat) :
    film (stepBy (fire (Tern.frame x k)) d) (-1)=
      run (Tern.invert x k) (31+39*d) (site (k+1+d)) := by
  rw [film,DrumMirror.Rail.shift,stepBy]
  unfold Recurrent.frame
  rw [Recurrent.translate,← run_add,fire,shifted,← run_add,changed,shifted,site]
  congr 1 <;> omega

theorem persistent (p : Policy) (n : Nat) (u : Data) (tail : Row) (j k v : Nat)
    (l : k≤n) (e : active (mode p j)=true) (h : j<v) :
    let x := row p n u tail
    delivered x (issue n j k) (due n v)=
      xor (Tern.pin x (due n v)) (active (mode p v) && decide (lane p j=lane p v)) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have a := (((epoch p n u tail j).trial l e).enter.1.later d).arrival
  rw [← compose,← place,← stepBy_add,afterVeto] at a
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


end Rule30.DrumPitch.Carry.Duplex.Socket
