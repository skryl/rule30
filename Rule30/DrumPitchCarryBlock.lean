import Rule30.DrumPitchCarrySlot

/-! All ten combinations of an incoming phase and a pin bit implement one ordinary Tern instruction. -/
namespace Rule30.DrumPitch.Carry
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open Two.Feedback Penta

def input (s : Fin 5) (b : Bool) := label s+2048*b.toNat
def segmentBounds (s : Fin 5) (b : Bool) : DrumMirror.Rail.Bounds :=
  [
  [(22, "33313"), (24, "31333"), (24, "33331")],
  [(21, "33313"), (20, "33133"), (20, "33331")],
  [(20, "33133"), (20, "33331"), (22, "33331")],
  [(20, "33331"), (22, "33331"), (22, "33313")],
  [(22, "33331"), (22, "33313"), (24, "31333")],
  [(23, "33331"), (23, "33331"), (23, "33331")],
  [(20, "33331"), (22, "33331"), (22, "33313")],
  [(20, "33331"), (20, "33133"), (20, "33331")],
  [(18, "33331"), (21, "33313"), (20, "33133")],
  [(24, "33313"), (27, "13333"), (27, "33331")]][5*b.toNat+s.val]!

theorem normal : ∀s b,DrumMirror.Rail.check 20 (label (Five.act b s)) (plain 1)
    (segmentBounds s b) 20 (input s b)=true := by decide +kernel

theorem pattern : ∀s b,(input s b).testBit 11=b ∧
    (evolve (join 1 19 153202 (input s b)) 8).testBit 22=Cord.beam b s ∧
    (∀i : Fin 8,(input s b).testBit (12+i.val)=(Five.packet s).testBit i.val) :=
  by decide +kernel

def phaseAt (x : Row) (s : Fin 5) := Has x 12 8 (Five.packet s)
def Block (x : Row) (b : Bool) :=
  x 11=b ∧ ∀s,phaseAt x s → probe x=Cord.beam b s ∧ phaseAt (stepBy x 1) (Five.act b s)

variable {x : Row} {ys : List Nat} {b : Bool} {n i : Nat} {s : Fin 5}

theorem phaseIn (h : Has x 0 20 (input s b)) : phaseAt x s := by
  intro j l
  rw [← (pattern s b).2.2 ⟨j,l⟩,h _ (by change 12+j<20;omega)]
  congr 1
  change (0:Int)+↑(12+j:Nat)=12+↑j
  omega

theorem one (h : Held x (plain 1++ys) 20 (input s b)) :
    Block x b ∧ Held (stepBy x 1) ys 20 (input (Five.act b s) false) := by
  have z := h.pass (safePlain 1) (normal s b)
  refine ⟨⟨(h.data 11 (by decide)).symm.trans (pattern s b).1,?_⟩,z⟩
  intro u hu
  have e : u=s := DrumPitch.unique _ _ fun j =>
    (hu _ j.isLt).trans (phaseIn h.data _ j.isLt).symm
  rw [e]
  have d : DrumMirror.Rail.Tape x (153202::153202::153202::ys) := h.tape
  have a := ((d.next single).1.append h.data).after (m:=23) 8 (by decide)
  exact ⟨(a 22 (by decide)).symm.trans (pattern s b).2.1,phaseIn (b:=false) z.data⟩

theorem within (h : Held x (plain n++ys) 20 (input s b)) (l : i<n) :
    Block (stepBy x i) (if i=0 then b else false) := by
  induction i generalizing x s n b with
  | zero =>
    rw [show n=1+(n-1) by omega,plain_add,List.append_assoc] at h
    rw [stepBy_zero]
    exact (one h).1
  | succ i ih =>
    rw [show n=1+(n-1) by omega,plain_add,List.append_assoc] at h
    have d := ih (one h).2 (by omega)
    rw [← stepBy_add,Nat.add_comm 1] at d
    simpa using d

end Rule30.DrumPitch.Carry
