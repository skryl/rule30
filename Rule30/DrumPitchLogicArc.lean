import Rule30.DrumPitchLogicExtra

/-! All paths start and end with a twenty-cell packet. The physical pin and lamp have the same coordinates as in Socket. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open DrumMirror.Rail (Tape)

variable {i : Extra} {x : Row} {ys : List Nat}

theorem nextBlock (h : Held x (seq i++ys) 20 (spec i).input) :
    Held (stepBy x 1) ys 20 (spec i).output := h.pass (guarded i) (paths i)

theorem halfBlock (h : Held x (seq i++ys) 20 (spec i).input) :
    Has (Recurrent.frame x 1) (-19) (19+(edge i).1) (joined i) ∧
    Tape (jump (film x)) (153202::ys) := by
  have c := guarded i
  rw [seq,List.all_cons,Bool.and_eq_true,List.all_cons,Bool.and_eq_true] at c
  have u : Held x ([(spec i).a]++((spec i).b::153202::ys)) 20 (spec i).input := h
  have z := u.pass (by rw [List.all_cons,c.1];rfl) (openings i)
  obtain ⟨a,b⟩ := z.tape.next c.2.1
  rw [toJump,show (2:Nat)=1+1 by rfl,frame_add]
  exact ⟨a.append z.data,b⟩

private theorem short (h : Held x (seq i++ys) 20 (spec i).input) :
    Has (film x) (-28) (spec i).n (early i) := by
  have u := Stride.sound (halfBlock h).1 (pins i).2.2
  rw [(pins i).1] at u
  intro j l
  rw [atStart,DrumMirror.Rail.shift,u j l]
  congr 1
  omega

theorem long (h : Held x (seq i++ys) 20 (spec i).input) :
    Has (run (film x) 8) (-20) (spec i).m (late i) := by
  have u := Stride.sound (halfBlock h).1 (beams i).2.2
  rw [(beams i).1] at u
  intro j l
  rw [atStart,shifted,← run_add,u j l]
  congr 1
  omega

theorem contacts (h : Held x (seq i++ys) 20 (spec i).input) :
    film x (-1)=pinVal i ∧ read (film x)=beamVal i :=
  ⟨((short h) 27 (pins i).2.1).symm,((long h) 19 (beams i).2.1).symm⟩


end Rule30.DrumPitch.Carry.Duplex.Socket.Logic
