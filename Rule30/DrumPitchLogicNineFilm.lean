import Rule30.DrumPitchLogicNineInput
import Rule30.DrumPitchLogicNineRoute

/-! One finite patch contains the entire input. Slot j receives the
OR of the eastern raw sample at (564j,570j−1) and the single data
lamp with group index j−period when nonnegative. These copies are
external interventions. No labels or runtime decisions are required. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Radix
open Penta.Toll.Swift.Nine (Code)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

variable {α : Type} (c : Code α) (g : Header α)

def install := stockRow (program c g) c.period

def patchFor (w : List α) :=
  payload (program c g) (c.seedBit w) (2*(c.period*w.length))

def filmFor (w : List α) :=
  launch ((install c g).row (patchFor c g w)) c.period c.pos

theorem patchSize (w : List α) : (patchFor c g w).length=12*(c.period*w.length) := by
  rw [patchFor,payload,List.length_ofFn]
  omega

theorem filmRuns (w : List α) : Runs c g w (filmFor c g w) := by
  refine ready (program c g) c.period c.pos (cycle c g) _ _ ?_ ?_
  · apply Bool.eq_false_iff.mpr
    rw [ne_eq,c.seedBit_iff]
    rintro ⟨i,h,e⟩
    have := (c.rootRange w[i]).1
    omega
  intro i l
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,c.seedBit_iff]
  intro a
  have := a.bounds
  omega

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Radix
