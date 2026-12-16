import Rule30.CopperGuardReedWicket
import Rule30.CopperGuardReedPulse
/-! Each chosen Pulse head now drives a physical Wicket. A missed
first report restores the gate for the next frame. The unbounded
equivalence deliberately refers to actual local tests, which can
include later reports unrelated to the source. -/
namespace Rule30.Copper.GuardReed
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1300000

open Coupler
open GuardPost (visit)
open Penta

variable (p : Two.CM.Table) (s : Two.CM.State) (j r : Nat)

def entered := run (sensor p s j r) (visit p s j r+8)

theorem delivered :
    Wicket.Ready (entered p s j r) (receiver p s j r-7) ∧
    (entered p s j r (receiver p s j r-4)=false ↔ Chorus.flag p s j) := by
  have f : Head (run (sensor p s j r) (visit p s j r)) (receiver p s j r) := cover ..
  obtain ⟨v,q⟩ := sample f
  refine ⟨v,?_⟩
  rw [entered,q,←rawPulse p s j r]
  simp

theorem reopened (g : ¬Chorus.flag p s j) :
    Wicket.Ready (run (entered p s j r) 11) (receiver p s j r-7) := by
  have h := delivered p s j r
  apply Wicket.rearm h.1
  rw [show receiver p s j r-7+3=receiver p s j r-4 by omega]
  exact (show ∀a : Bool,a≠false → a=true by decide) _ (mt h.2.mp g)

theorem physical (k : Nat) :
    Wicket.FirstLow (entered p s j r) (receiver p s j r-7) k ↔
      onset (run (sensor p s j r) (visit p s j r)) (receiver p s j r-7) k := by
  rw [entered,run_add]
  exact firstLow (rest (cover ..))

end Rule30.Copper.GuardReed
