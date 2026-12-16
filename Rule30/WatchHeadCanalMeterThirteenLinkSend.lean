import Rule30.WatchHeadCanalMeterThirteenLinkTable

/-! The two-slot sender places a fully regenerated packet one
station to the west. No hypotheses on the eastern continuation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Link
open Packet

set_option maxRecDepth 7000 in
set_option maxHeartbeats 25000000 in
theorem certificate : check 12 begin path=true ∧ path.length=142 := by decide +kernel

variable {x : Row} {b : Int}

theorem Start.fire (h : Start x b (true,true)) :
    trace x (b-41) 12 142 ∧ Pulse (run x 142) (b-41) := by
  have a : ∀i : Fin 41,(0xb43a3761b3:Nat).testBit i.val=ground 11 (40-i.val) :=
    by decide +kernel
  have l : Has x (b-41+1) 41 0xb43a3761b3 := by
    intro i hi
    rw [show b-41+1+↑i=b-↑(40-i:Nat) by omega,h.1]
    exact a ⟨i,hi⟩
  have u := h.2
  rw [show b+1=b-41+1+↑(41:Nat) by omega] at u
  have r : begin.holds x (b-41) := ⟨45,by decide,l.append u⟩
  have p := verified h.1.west r certificate.1
  rw [certificate.2] at p
  exact ⟨p.1,p.1.2.phase (by decide),p.2⟩

theorem route {n : Nat} (h : Start x (bearing n) (true,true)) :
    First x 41 (entry n) ∧ Pulse (run x (entry n)) 41 := by
  have g := deliver h.fire.1 h.fire.2 (distance n)
  rwa [show bearing n-41-41*↑(distance n)=41 by unfold bearing distance;omega] at g

theorem Start.line {p : Two.Data} {n : Nat} (h : Start x (bearing n) p) : Lower x 41 10 := by
  have r := Fork.westward h.1 (distance n+1)
  rw [show bearing n-41*↑(distance n+1:Nat)=41 by unfold bearing distance;omega] at r
  exact r.phase (by unfold distance;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Link
