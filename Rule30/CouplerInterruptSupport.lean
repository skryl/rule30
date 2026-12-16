import Rule30.CouplerInterruptBack

/-! At the start of a cycle with a future Climb header, the next
twenty-eight sites take one of four values. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
namespace Interrupt

def Continuation (x : Row) (d : Int) :=
  (CanalClimb.stage 0).At (run x 16) (d+123)

variable {x : Row} {d : Int}

theorem Continuation.lower (h : Continuation x d) : Lower x d 0 := by
  have q := CanalClimb.turnback (t:=0) (d:=d+123) h
  rw [show d+123-123=d by omega] at q
  exact q.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem Continuation.endpoint (h : Continuation x d) :
    (layer 0).holds (run x 16) d := by
  let q : Nat := 0x3cfe56f7b9a381e908475a6117ce74a
  have f : ∀ i : Fin 123, q.testBit i.val=ground 0 (122-i.val) := by decide +kernel
  have a : Has (run x 16) (d+1) 123 q := by
    intro i hi
    rw [show d+1+↑i=d+123-↑(122-i:Nat) by omega,h.1]
    exact f ⟨i,hi⟩
  have e := h.2
  rw [show d+123+1=d+1+↑(123:Nat) by omega] at e
  have g := a.append e
  rw [show Plan.Packed.join 1 123 q (CanalClimb.stage 0).word=
    0xf09a96d988bc335fec5294e3cfe56f7b9a381e908475a6117ce74a by decide +kernel] at g
  exact ⟨0xf09a96d988bc335fec5294e3cfe56f7b9a381e908475a6117ce74a,by decide,g⟩

theorem Continuation.support (h : Continuation x d) : (layer 16).holds x d := by
  have f (i : Nat) (e : i≤16) : (layer i).holds (run x (16-i)) d := by
    induction i with
    | zero => exact h.endpoint
    | succ i ih =>
      have u := ih (by omega)
      rw [show 16-i=16-(i+1)+1 by omega,run] at u
      exact Band.back (checked ⟨i,e⟩) u
  exact f 16 (by decide)

end Interrupt
end Rule30.Coupler
