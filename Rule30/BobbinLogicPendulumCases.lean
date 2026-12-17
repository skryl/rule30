import Rule30.BobbinLogicPendulumFlow

/-! Concrete initial cases. Sweeps 3 and 4 are both silent for this
block. The first four actual decisions occur on sweeps 1, 2, 5, 6. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pendulum
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 25000

theorem firstFour : Event 0 0 ∧ Event 1 1 ∧ Event 2 4 ∧ Event 3 5 ∧
    offset 0=1 ∧ offset 1=1 ∧ offset 4=3 ∧ offset 5=4 := by
  unfold Event
  decide +kernel

theorem threshold {K : Nat} (h : Limit K) : 4≤K :=
  (h.events (k:=3)).mp ⟨5,firstFour.2.2.2.1⟩

theorem firstExamples :
    Tap.Low 0 0 ∧ Tap.Low 4 1 ∧ Tap.Low 24 4 ∧ Tap.Low 124 5 := by
  obtain ⟨a,b,c,d,_⟩ := firstFour
  exact ⟨Tap.firstLow a 1 rfl (by decide),Tap.firstLow b 1 rfl (by decide),
    Tap.firstLow c 1 rfl (by decide),Tap.firstLow d 1 rfl (by decide)⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Pendulum
