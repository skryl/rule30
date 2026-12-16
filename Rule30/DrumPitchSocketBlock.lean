import Rule30.DrumPitchSocketCode

/-! The register is sampled seventeen ticks after a normalized block starts. A three-command block lasts thirty-nine ticks and shifts the register eighteen sites west. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open DrumMirror.Rail (Tape)

def film (x : Row) := shift (run x 17) (-7)
def jump (y : Row) := shift (run y 9) 19
def read (y : Row) := run y 8 (-1)
def release (y : Row) := shift (run y 22) 25
def fire (y : Row) := shift (run (toggle (run y 8) (-1)) 14) 25

theorem atStart (x : Row) : film x=shift (run (Recurrent.frame x 1) 4) (-13) := by
  funext i
  rw [film,shift,shift]
  unfold Recurrent.frame
  rw [Recurrent.translate,← run_add]
  congr 1
  omega

theorem toJump (x : Row) : jump (film x)=Recurrent.frame x 2 := by
  funext i
  rw [jump,shift,film,shifted,← run_add,Recurrent.frame]
  congr 1
  omega

theorem toRelease (x : Row) : release (film x)=stepBy x 1 := by
  funext i
  rw [release,shift,film,shifted,← run_add,stepBy,Recurrent.frame]
  congr 1
  omega

theorem lastTurn (y : Row) : Recurrent.frame (jump y) 1=release y := by
  funext i
  rw [Recurrent.frame,jump,shifted,← run_add,release,shift]
  congr 1
  omega

theorem aligned (y : Row) (d : Nat) :
    film (stepBy (release y) d)=Penta.Tern.frame y (1+d) := by
  funext i
  rw [film,shift,stepBy]
  unfold Recurrent.frame
  rw [Recurrent.translate,← run_add,release,shifted,
    ← run_add,Penta.Tern.frame]
  congr 1 <;> omega

theorem place (x : Row) (d : Nat) : film (stepBy x d)=Penta.Tern.frame (film x) d := by
  funext i
  rw [film,shift,stepBy]
  unfold Recurrent.frame
  rw [Recurrent.translate,← run_add,
    Penta.Tern.frame,film,shifted,← run_add]
  congr 1 <;> omega

theorem atLamp (y : Row) (k : Nat) : read (Penta.Tern.frame y k)=Penta.Tern.lamp y k := by
  unfold read Penta.Tern.frame
  rw [Recurrent.translate,← run_add,Penta.Tern.lamp]

theorem compose (y : Row) (i k : Nat) :
    Penta.Tern.frame y (i+k)=Penta.Tern.frame (Penta.Tern.frame y i) k := by
  funext j
  unfold Penta.Tern.frame
  rw [Recurrent.translate,← run_add]
  congr 1 <;> omega

theorem zero (y : Row) : Penta.Tern.frame y 0=y := by
  funext j
  simp [Penta.Tern.frame,run]

variable {i : Idx} {x : Row} {ys : List Nat}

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

theorem short (h : Held x (seq i++ys) 20 (spec i).input) :
    Has (film x) (-28) (spec i).n (early i) := by
  have u := Stride.sound (halfBlock h).1 (pins i).2.2
  rw [(pins i).1] at u
  intro j l
  rw [atStart,shift,u j l]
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

end Rule30.DrumPitch.Carry.Duplex.Socket
