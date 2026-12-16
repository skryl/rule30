import Rule30.MovingReelRetryPackets

/-! Diagnostic interventions isolate the two physical roles.
Changing only the busy bit reverses the receiver decision with
the packet intact. Changing only packet site 3 extinguishes
all subsequent alarms, even at a busy visit. -/
namespace Rule30.MovingReel
namespace Retry
open CyclicScan ForwardLoom.Braid
open Routing.Op (LeftEq readied)
open Packet (Has)

def toggle (x : Row) (j : Int) : Row := fun i => if i=j then !x i else x i

variable {i : Retry} {x : Row} {s : Register}

theorem shifted (x : Row) :
    Twin.after (view x 2) 4 (-2)=run x 4 := by
  funext j
  rw [Twin.after,view_run,view,view,show (2:Int)+(-2+j)=j by omega]

theorem disrupted (g : Arrival (view x 2) feeder i) (h : i≠.quiet) :
    Operating (toggle x 3) 4 .quiet := by
  let z := view (toggle x 3) 2
  have l : LeftEq z (Retry.gate.load feeder) := by
    intro j u
    rw [show z=view (toggle x 3) 2 by rfl,view,toggle,if_neg (by omega)]
    exact g.1 _ u
  have d : Has z 0 5 i.flip := by
    have eq : ∀r : Retry,∀k : Fin 5,r.flip.testBit k.val=
        (if k.val=1 then !r.output.testBit k.val else r.output.testBit k.val) := by
      intro r;cases r <;> decide +kernel
    intro k a
    rw [eq i ⟨k,a⟩,g.2 _ a]
    change (if k=1 then !x (2+(0+↑k)) else x (2+(0+↑k)))=toggle x 3 (2+(0+↑k))
    simp only [toggle,show (2:Int)+(0+↑k)=3 ↔ k=1 by omega]
  obtain ⟨p,u⟩ := readied Retry.gateSafe l
  have w := Relay.act (k:=0) p d (by decide) (i.lost h)
  rw [Twin.turn Retry.gate z (-2) (by decide),show Twin.after z Retry.gate.ticks (-2)=run (toggle x 3) 4 from shifted _] at w u
  exact ⟨u,w⟩

theorem switched (g : Arrival (view x 2) feeder i) (h : i≠.quiet) :
    Operating (toggle x 2) 4 i.next := by
  have w : Arrival (view (toggle x 2) 2) feeder i.next := by
    constructor
    · intro j a
      rw [view,toggle,if_neg (by omega)]
      exact g.1 _ a
    have eq : ∀k : Fin 5,i.next.output.testBit k.val=
        (if k.val=0 then !i.output.testBit k.val else i.output.testBit k.val) := by
      cases i with
      | quiet => exact False.elim (h rfl)
      | _ => decide
    intro k a
    rw [eq ⟨k,a⟩,g.2 _ a,view,view]
    simp only [toggle,show (2:Int)+(0+↑k)=2 ↔ k=0 by omega]
  have u := w.taken
  rwa [shifted] at u

theorem hot (a : s.answer=false) (k : Nat) :
    phase (initial s.answer) k≠.quiet := by
  rw [phase.initial,a]
  by_cases u : k%2=0 <;> simp [u]

theorem Born.veto (g : Born x s) (a : s.answer=false) (k t : Nat) :
    let y := toggle (run x (contactTime k)) 3
    ¬lamp.fires (run y t) ∧ ¬watch y t :=
  (disrupted (g.atGate k) (hot a k)).silent (by decide) t

theorem Born.reverse (g : Born x s) (a : s.answer=false) (k : Nat) :
    let y := toggle (run x (contactTime k)) 2
    Has y 3 4 3 ∧ (lamp.fires (run y 1107) ↔ k%2=0) := by
  constructor
  · intro j l
    have u := (g.cells k).2.1
    rw [a,if_neg (by decide)] at u
    rw [toggle,if_neg (by omega)]
    exact u _ l
  rw [((switched (g.atGate k) (hot a k)).detect (by decide) 1107).1]
  have u : (phase (initial s.answer) k).next=.ready ↔ k%2=0 := by
    rw [phase.initial,a]
    by_cases q : k%2=0 <;> simp [q,Retry.next]
  constructor
  · rintro ⟨j,w,h⟩
    rw [show j=0 by unfold moment speed at w;omega,phase] at h
    exact u.mp h
  intro h
  exact ⟨0,rfl,u.mpr h⟩

end Retry
end Rule30.MovingReel
