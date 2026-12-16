import Rule30.CyclicScanHubInstall
import Rule30.ForwardLoomBraidRelayPeriod

/-! Launch an infinite Relay controller from an actual finite scan.
The generated bit and the entire eastern exterior are free at launch. -/
namespace Rule30.CyclicScan.Hub
open ForwardLoom.Braid
open ForwardLoom.Braid.Relay (Mode live Holds rebuild readGate)
open Routing.Op (LeftEq)
set_option Elab.async false

namespace Endless

def receiver (j : Int) (p : Relay.Plan) (b : Bool) :=
  shell j ((rebuild b).load (p.deck 0))

def board (w : Input) (j : Int) (p : Relay.Plan) (b : Bool) :=
  CyclicScan.Canal.load w j (receiver j p b)

def setup (m : Nat) := Gate.stage m+12

variable {x : Row} {j : Int} {p : Relay.Plan} {d b : Bool}

theorem restore (h : Entry x j (receiver j p b) d) :
    let z := view (run x 12) (j-18)
    z=p.seed d b z := by
  obtain ⟨l,g⟩ := h.packet
  have r := Relay.reset l g
  have f : Relay.resetRow (view x (j-8))=view (run x 12) (j-18) := by
    rw [Relay.resetRow,view_run]
    funext i
    simp only [view]
    congr 1
    omega
  rw [f] at r
  dsimp only
  funext i
  rw [Relay.Plan.seed]
  split
  next a => exact r.1 i a
  split
  next a =>
    have w := r.2 i.toNat (by omega)
    rw [show (0:Int)+↑i.toNat=i by omega] at w
    exact w.symm
  rfl

variable (w : Input) (j : Int) (p : Relay.Plan) (b : Bool)

theorem actual :
    let z := view (run (board w j p b) (setup w.length)) (j-18)
    z=p.seed (Gate.survives w) b z := by
  rw [setup,run_add]
  exact restore (CyclicScan.Canal.handoff w j (receiver j p b))

theorem every (k : Nat) :
    let y := run (board w j p b)
    let t := setup w.length+29*k
    let i := j-18-16*↑k
    let d := Gate.survives w
    y t (i+13)=p.memory d b k ∧ y t i=p.pin b k ∧ y t (i+8)=false ∧
      y (t+17) (i+2)=p.memory d b (k+1) ∧ y (t+29) (i-3)=p.memory d b (k+1) := by
  have u := actual w j p b
  let z := view (run (board w j p b) (setup w.length)) (j-18)
  have g := p.observe (Gate.survives w) b z k
  change z=p.seed (Gate.survives w) b z at u
  dsimp only at g ⊢
  rw [←u] at g
  unfold z at g
  simp only [view_run,view,←run_add,Relay.site] at g
  simpa only [←Nat.add_assoc,←Int.add_assoc,Int.sub_eq_add_neg,Int.neg_mul] using g

end Endless

end Rule30.CyclicScan.Hub
