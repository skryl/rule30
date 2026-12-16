import Rule30.DrumPitchSocket

/-! Sixteen additional block certificates for the split lamp columns and the arbitrary two-bit update. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open Stride
abbrev Extra := Fin 16

def spec (i : Extra) : Socket.Cell := [
  ⟨320585, 152899, 494063, 730185, 35, "31", 23, "3333", [(22, "33313"), (22, "31333"), (21, "33331")]⟩,
  ⟨730185, 154634, 179793, 320585, 33, "31", 23, "3333", [(22, "33331"), (22, "31333"), (20, "33331")]⟩,
  ⟨320585, 154634, 179793, 730185, 35, "31", 25, "3333", [(22, "33313"), (23, "33331"), (24, "33313")]⟩,
  ⟨107593, 154634, 179793, 205897, 34, "13", 22, "133311", [(20, "33133"), (21, "13333"), (23, "13333")]⟩,
  ⟨205897, 154634, 179793, 107593, 34, "31", 24, "3333", [(20, "33331"), (22, "33331"), (25, "33331")]⟩,
  ⟨975945, 154628, 168368, 205897, 33, "31", 22, "3333", [(21, "33313"), (22, "31333"), (20, "33133")]⟩,
  ⟨320585, 153003, 493719, 107593, 35, "31", 24, "3333", [(22, "33313"), (23, "31333"), (22, "33331")]⟩,
  ⟨730185, 153003, 493719, 730185, 33, "31", 23, "113331", [(22, "33331"), (22, "33133"), (21, "33133")]⟩,
  ⟨205897, 153003, 493719, 975945, 34, "31", 23, "3333", [(20, "33331"), (21, "33331"), (22, "33313")]⟩,
  ⟨975945, 153003, 493719, 205897, 33, "31", 21, "3333", [(21, "33313"), (19, "33331"), (20, "33133")]⟩,
  ⟨730185, 152896, 425083, 320585, 33, "31", 23, "3333", [(22, "33331"), (21, "33331"), (22, "33331")]⟩,
  ⟨205897, 152920, 139966, 975945, 34, "31", 23, "313311", [(20, "33331"), (22, "31333"), (21, "33331")]⟩,
  ⟨975945, 152904, 350262, 320585, 33, "31", 22, "3333", [(21, "33313"), (20, "33331"), (22, "33331")]⟩,
  ⟨730185, 152904, 350262, 730185, 33, "31", 23, "3333", [(22, "33331"), (22, "33313"), (21, "33331")]⟩,
  ⟨205897, 152904, 350262, 107593, 34, "31", 23, "3333", [(20, "33331"), (23, "31333"), (25, "31333")]⟩,
  ⟨320585, 152904, 350262, 205897, 35, "31", 23, "3333", [(22, "33313"), (21, "33331"), (23, "13333")]⟩][i.val]!

def seq (i : Extra) := [(spec i).a,(spec i).b,153202]
def edge (i : Extra) := (spec i).path.head!
def ready (i : Extra) := evolve (join 1 19 (spec i).a (spec i).input) 13
def joined (i : Extra) := join 1 19 (spec i).b (ready i)
def early (i : Extra) := evolve (joined i) 4
def late (i : Extra) := evolve (joined i) 12
def pinVal (i : Extra) := (early i).testBit 27
def beamVal (i : Extra) := (late i).testBit 19

private def alphabet : List Nat :=
  [152899,494063,153202,154634,179793,154628,168368,153003,493719,152896,
   425083,152920,139966,152904,350262]

private theorem letters : ∀i,(seq i).all (fun q => decide (q∈alphabet))=true := by decide +kernel

set_option maxHeartbeats 30000000 in
private theorem safeLetters : alphabet.all safe=true := by decide +kernel

theorem guarded (i : Extra) : (seq i).all safe=true := by
  rw [List.all_eq_true]
  intro q h
  exact List.all_eq_true.mp safeLetters q (of_decide_eq_true (List.all_eq_true.mp (letters i) q h))

theorem paths : ∀i,check 20 (spec i).output (seq i) (spec i).path 20 (spec i).input=true :=
  by decide +kernel

theorem openings : ∀i,check (edge i).1 (ready i) [(spec i).a] [edge i] 20 (spec i).input=true :=
  by decide +kernel

theorem pins : ∀i,elapsed (Stride.parse (spec i).pin)=4 ∧ 28≤(spec i).n ∧
    checkSteps (early i) (spec i).n (19+(edge i).1) (joined i) (Stride.parse (spec i).pin)=true :=
  by decide +kernel

theorem beams : ∀i,elapsed (Stride.parse (spec i).lamp)=12 ∧ 20≤(spec i).m ∧
    checkSteps (late i) (spec i).m (19+(edge i).1) (joined i) (Stride.parse (spec i).lamp)=true :=
  by decide +kernel


end Rule30.DrumPitch.Carry.Duplex.Socket.Logic
