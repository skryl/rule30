import Rule30.MovingReelRetrySwitch

/-! At the interface, 0110 covers the receiver bit and the three
nearest packet bits exactly on acceptance. This equivalence is at
contact times. The larger stationary alarm covers every tick. -/
namespace Rule30.MovingReel
namespace Retry
open ForwardLoom.Braid (view)
open Packet (Has)
variable {x : Row} {s : Register} {i : Retry}

theorem letter (g : Arrival (view x 2) feeder i) :
    Has x 2 4 6 ↔ x 3=true ∧ x 2=false := by
  constructor
  · intro p
    exact ⟨(p 1 (by decide)).symm,(p 0 (by decide)).symm⟩
  rintro ⟨a,b⟩
  have u : i=.ready := by
    have q := g.2 1 (by decide)
    have r := g.2 0 (by decide)
    change i.output.testBit 1=x 3 at q
    change i.output.testBit 0=x 2 at r
    rw [a] at q
    rw [b] at r
    clear g
    cases i with
    | busy => exact False.elim ((by decide : ¬Retry.busy.output.testBit 0=false) r)
    | quiet => exact False.elim ((by decide : ¬Retry.quiet.output.testBit 1=true) q)
    | ready => rfl
  subst i
  intro k l
  have a := g.2 k (by omega)
  rw [view,Int.zero_add] at a
  exact a

theorem Born.acceptedWord (h : Born x s) (k : Nat) :
    lamp.fires (run x (reportTime k)) ↔ Has (run x (contactTime k)) 2 4 6 := by
  rw [h.accepts,letter (h.atGate k)]

theorem Born.receipt (h : Born x s) (k : Nat) :
    let y := run x (41+speed*k)
    (Has y 0 3 0 ↔ lamp.fires (run x (reportTime k))) ∧
    (Has y 0 3 4 ↔ s.answer=false ∧ k%2=0) ∧
    (Has y 0 3 6 ↔ s.answer=true) := by
  let j := phase (initial s.answer) k
  let y := run x (41+speed*k)
  have a := (h.operates.each k).2
  have w (r : Nat) : Has y 0 3 r ↔
      ∀i : Fin 3,r.testBit i.val=(pins j.readout.a j.readout.b j.readout.c).testBit i.val := by
    constructor
    · intro q i
      exact (q _ i.isLt).trans (a _ i.isLt).symm
    intro u i l
    exact (u ⟨i,l⟩).trans (a _ l)
  dsimp only
  unfold y at w
  rw [w,w,w,h.accepts,h.status,(h.cells k).2.2]
  unfold j
  rw [phase.initial]
  cases s.answer <;> by_cases e : k%2=0
  all_goals first | rw [e] | rw [show k%2=1 by omega]
  all_goals decide +kernel

end Retry
end Rule30.MovingReel
