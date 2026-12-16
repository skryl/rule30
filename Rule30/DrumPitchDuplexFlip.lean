import Rule30.DrumPitchDuplexGroup

/-! One intervention at an issue lamp toggles exactly its own stored bit in either direction. The other payload survives. -/
namespace Rule30.DrumPitch.Carry.Duplex
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open Stride
open Recurrent (translate)

def hit (b : Data) := evolve (join 1 19 153202 (sw b)) 8
def edit (b : Data) := EdgeTrain.edit (hit b) 22 (!(front b))
def late (b : Data) := evolve (edit b) 5
def width (b : Data) := [26,28,29,27][b.val]!
def len (b : Data) := [19,20,21,19][b.val]!
def start (b : Data) := Stride.parse (["3311","1133","3131","3131"][b.val]!)
def stop (b : Data) := Stride.parse (["311","311","131","311"][b.val]!)
def path (b : Data) : DrumMirror.Rail.Bounds := [
  [(18,"33331"),(21,"33313")],[(22,"33331"),(20,"33133")],
  [(22,"33331"),(22,"33313")],[(20,"33133"),(20,"33331")]][b.val]!

theorem directly : ∀b,(hit b).testBit 22=front b := by decide +kernel

theorem checks : ∀ b : Data, elapsed (start b)=8 ∧
    checkSteps (hit b) (width b) 39 (join 1 19 153202 (sw b)) (start b)=true ∧
    elapsed (stop b)=5 ∧ checkSteps (late b) (len b) (width b) (edit b) (stop b)=true ∧
    DrumMirror.Rail.check 20 (core (invert b)) [153202,153202] (path b) (len b) (late b)=true :=
  by decide +kernel

variable {b : Data} {x : Row} {ys : List Nat}

theorem emit (h : Held x (plain 1++ys) 20 (sw b)) : probe x=front b := by
  have u : DrumMirror.Rail.Tape x (153202::153202::153202::ys) := h.tape
  have z := ((u.next single).1.append h.data).after (m:=23) 8 (by decide)
  refine (z 22 (by decide)).symm.trans ?_
  exact directly b

theorem first (h : Held x (plain 1++ys) 20 (sw b)) :
    Held (revise x) ([153202,153202]++ys) (len b) (late b) := by
  have u : DrumMirror.Rail.Tape x (153202::153202::153202::ys) := h.tape
  obtain ⟨p,g⟩ := u.next guarded.1
  constructor
  · intro i lo hi
    refine Eq.trans ?_ (g i lo hi)
    change run (changed x) 5 (i-6)=run x 13 (i-6)
    rw [show 13=8+5 by rfl,run_add]
    apply light_cone
    intro j _ high
    rw [changed,toggle,if_neg (by omega)]
  have r := sound (p.append h.data) (checks b).2.1
  rw [(checks b).1] at r
  have e : changed x=EdgeTrain.put (run x 8) 11 (!(front b)) := by
    funext j
    rw [changed,toggle,EdgeTrain.put]
    split
    · subst j;exact congrArg Bool.not (emit h)
    rfl
  have t : Has (changed x) (-11) (width b) (edit b) := by
    rw [e]
    exact DrumMirror.replace r 22 (!(front b))
  have z := sound t (checks b).2.2.2.1
  rw [(checks b).2.2.1] at z
  intro i l
  rw [z _ l,revise]
  congr 1
  omega

theorem swap (h : Held x (plain 1++ys) 20 (sw b)) :
    Held (reverse x) ys 20 (core (invert b)) := by
  have u := (first h).pass guarded.2 (checks b).2.2.2.2
  have a : frame (revise x) 2=reverse x := by
    funext i
    unfold frame revise reverse
    rw [translate,← run_add]
    congr 1
    omega
  rw [show ([153202,153202] : List Nat).length=2 by rfl,a] at u
  exact u

theorem flip {g : Mode} (h : Held x (cmd g++ys) 20 (source g b)) (l : lit g=true) :
    Held (reverse (stepBy x 4)) ys 20 (core (invert b)) := by
  have a := cut h 4 (by decide)
  rw [show 3*4=12 by rfl,(contact g b l).1,(contact g b l).2] at a
  exact swap a

end Rule30.DrumPitch.Carry.Duplex
