import Rule30.DrumPitchCarryRun

/-! A single changed lamp on any selected high kills every subsequent pin. This is a diagnostic on a second orbit. -/
namespace Rule30.DrumPitch.Carry
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open Penta

theorem dates (n j k d : Nat) (r : Bool) (l : k≤n) :
    let m := issue n j k r
    let v := due n (j+1+d)
    let t := leftBlocks n k r+due n d
    m+1+t=v ∧ 31+39*t=39*v-(39*m+8) := by
  dsimp only
  unfold issue due leftBlocks
  rw [Nat.mul_add (span n) (j+1) d,Nat.mul_succ (span n) j]
  have : col r≤4 := by cases r <;> decide
  unfold span
  omega

variable (p : Policy) (n : Nat) (q b : Bool) (tail : Row) (j k : Nat)

theorem trial (l : k≤n) (c : Bool)
    (s : state p q b j=(trialQ (p j).1 c,trialB (p j).1 c)) :
    Live p n (j+1)
      (stepBy (reverse (stage (row p n q b tail) (issue n j k (p j).1))) (leftBlocks n k (p j).1))
      (update (p j).2 (trialQ (p j).1 (!c)) (trialB (p j).1 (!c))) (!c) := by
  have z := (live p n q b tail).epoch j
  rw [s] at z
  have a := Live.trial (c:=c) z l
  rw [← stepBy_add,← location] at a
  exact a

theorem changedPin (l : k≤n) (c : Bool)
    (s : state p q b j=(trialQ (p j).1 c,trialB (p j).1 c)) :
    let x := row p n q b tail
    let m := issue n j k (p j).1
    let v := due n (j+1)
    Tern.pin x v=c ∧ run (Tern.invert x m) (39*v-(39*m+8)) (site v)=(!c) := by
  have a := (trial p n q b tail j k l c s).arrival
  rw [afterVeto] at a
  have z := dates n j k 0 (p j).1 l
  dsimp only [due,Nat.add_zero,Nat.mul_zero] at z
  rw [z.1,z.2] at a
  refine ⟨?_,a⟩
  rw [arrival,state,s]
  exact trialBit _ _

theorem extinguished (l : k≤n) (s : state p q b j=((p j).1,true)) (d : Nat) :
    let x := row p n q b tail
    let m := issue n j k (p j).1
    let v := due n (j+1+d)
    run (Tern.invert x m) (39*v-(39*m+8)) (site v)=false := by
  have u := trial p n q b tail j k l true s
  have a := (Live.silent u d).arrival
  rw [← stepBy_add,afterVeto] at a
  have z := dates n j k d (p j).1 l
  rw [z.1,z.2] at a
  exact a

end Rule30.DrumPitch.Carry
