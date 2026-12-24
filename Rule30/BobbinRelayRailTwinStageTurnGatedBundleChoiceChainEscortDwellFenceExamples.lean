import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellFenceSteps

/-! Both a fixed universal program with a divergent input and the small four-label loop rule out a finite-state turn detector. The small loop already imposes a numeric bound on its very first return. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

namespace Chain.Escort.Dwell.Fence
open Two.Residue (Machine)
open Balanced (beat)
open Flow.Paths (Point)

open Spine.Atlas (Sensor)
open Flash (demo)

def diverging := Charged.instanceCode Two.CM.example3 ⟨0,0,0⟩

theorem silentForever : ¬seen (Dwell.installed diverging) Spine.program.d := by
  rw [sizes.1]
  intro e
  have t := (Dwell.detector Two.CM.example3 ⟨0,0,0⟩).mp e
  exact Nat.lt_irrefl _ ((Two.CM.example3_result 0 0).mp t)

theorem interpreter {k r n : Nat} (u : horizon Spine.program.d r n≤k) :
    let i := Spine.entry diverging
    let j := iterateSource Spine.program.next i k
    let x := Dwell.installed diverging
    Visit x Spine.program.d k (strike Spine.program.d i j) ∧
    next x Spine.program.d (strike Spine.program.d i j)
      (strike Spine.program.d i (Spine.program.next j)) ∧
    ∀a : Sensor n Packet, ¬accurate x Spine.program.d i j (delay Spine.program j) r a :=
  missed fitsProgram (prepared Spine.program _) (Flash.positive _) silentForever u

theorem exampleRun {k r n : Nat} (u : horizon demo.d r n≤k) :
    let j := iterateSource demo.next 576 k
    Visit rowTwo demo.d k (strike demo.d 576 j) ∧
    next rowTwo demo.d (strike demo.d 576 j) (strike demo.d 576 (demo.next j)) ∧
    ∀a : Sensor n Packet, ¬accurate rowTwo demo.d 576 j (delay demo j) r a :=
  missed demoSupport (prepared demo 576) (by decide) silent u

theorem initialLimit {n r : Nat} (a : Sensor n Packet) (u : r≤346175)
    (v : accurate rowTwo demo.d 576 576 (delay demo 576) r a) : 637≤n := by
  have h := limit (prepared demo 576) (Nat.le_refl _) a v
  rw [numbers.2.2.1,horizon,show distance demo.d 576 1452=369273570960 by decide +kernel,
    show charge demo.d=580608000 by decide +kernel] at h
  unfold cutoff layers at h
  omega

end Chain.Escort.Dwell.Fence

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
