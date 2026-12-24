import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepMark

/-!
The marker leaves the old edge detector, first packet and switch repair untouched.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {N i j F : Nat}

theorem starts (u : i≤N) (v : j≤N) (c : Bool) (l : 123≤F) :
    Contrast.Starts (change (initial N i j c) F) (pulses N i j) c := by
  let x := initial N i j c
  let y := change x F
  let r := pulses N i j
  let t := endAt r
  have west (s : Nat) (d : s≤t) : (s : Int)-1015≤cursor x s := by
    unfold x
    rw [Bank.same (copies u v c) d]
    exact close u v c d
  have a : Copies y x t := by
    intro s d k _
    have b := west s d
    exact inner x F s _ (by unfold site;omega)
  have h := transferred a (unscheduled u v c)
  refine ⟨h.1,h.2,?_⟩
  rw [Bank.same a (Nat.le_refl t)]
  apply sameReturn (repaired u v c)
  · unfold Head.waitTicks
    split
    · decide
    split <;> decide
  intro s e
  funext k
  have b := west t (Nat.le_refl _)
  exact inner x F (t+s) (cursor x t+↑k) (by unfold site;omega)

theorem first (u : i≤N) (v : j≤N) (c : Bool) (l : 123≤F) :
    let x := change (initial N i j c) F
    let r := pulses N i j
    Head.Front x (-951) (endAt r) (odd r) c ∧
    cursor x (endAt r)=site (endAt r) (Head.front (odd r)) :=
  ⟨(starts u v c l).1,(starts u v c l).2.1⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark
