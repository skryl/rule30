import Rule30.QueueVetoDeliveryCommand

/-! A wired command exposes the actual two generated inputs.
The bit on the first tap travels west. The blocker on the second
tap stays on its moving ray and reaches the same gate. -/
namespace Rule30.QueueVeto.Delivery
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal hiding First
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Copper.GuardRetry (program current input tag)

structure Wired (b : Bool) (n : Nat) (w : Job) : Prop where
  saved : Saved (ready b n).c w
  scheduled : w.t=tick b w.i
  pair : ∃ v,(current b w.i).tape=w.a::w.b::v
  generated : (input b).length≤w.i

theorem rejected (b : Bool) (j n : Nat) (l : j≤n) : Wired b n (trial b j) := by
  refine ⟨preserved b j n l,(schedule b j).1,?_,?_⟩
  · exact ⟨_,(front j b).1⟩
  change (input b).length≤early j
  have p : (input b).length≤16 := by cases b <;> decide
  unfold early;omega

theorem wired (b : Bool) (n : Nat) : Wired b n (last b n) := by
  refine ⟨finalGate b n,(schedule b n).2,?_,?_⟩
  · exact ⟨_,(front n b).2⟩
  change (input b).length≤late n
  have p : (input b).length≤16 := by cases b <;> decide
  unfold late;omega

namespace Wired
variable {b : Bool} {n : Nat} {w : Job} (h : Wired b n w)
include h

theorem taps :
    (clock b n).tap (w.i+1)=w.stage.r ∧ (clock b n).tap (w.i+2)=w.stage.l := by
  rw [clock,Board.stretched,Board.stretched]
  exact h.saved.taps

theorem row : (clock b n).row (stamp b w.i)=frame (ready b n).c.x w.t := by
  rw [h.scheduled]
  rfl

theorem launch :
    let c := clock b n
    let x := c.row (stamp b w.i)
    x (c.tap (w.i+1))=w.a ∧ x (c.tap (w.i+2))=w.b ∧
    ∃ v, parse c (Queue.Fast.raw program).length x w.i (w.a::w.b::v)=true := by
  obtain ⟨v,u⟩ := h.pair
  refine ⟨?_,?_,v,(unique b n w.i _ _).mpr ⟨rfl,u.symm⟩⟩
  · rw [h.taps.1,h.row];exact h.saved.path.head
  rw [h.taps.2,h.row];exact h.saved.path.next

theorem throughout (t : Nat) (l : t≤flight w.stage.g) :
    let c := clock b n
    let y := frame (c.row (stamp b w.i)) t
    y (c.tap (w.i+1)-2*↑t)=w.a ∧ y (c.tap (w.i+2))=w.b ∧
    ∀i,c.tap (w.i+2)<i → i<c.tap (w.i+1)-2*↑t → y i=false := by
  dsimp only
  rw [h.row,h.taps.1,h.taps.2]
  exact h.saved.path.travel t l

theorem switchAt :
    let c := clock b n
    let x := meeting (ready b n).c w
    let z := switch x w.stage.j (kind w.stage.g)
    x (c.tap (w.i+2))=w.b ∧ z (c.tap (w.i+2))=(!w.b) ∧
    ∀i,i≠c.tap (w.i+2) → z i=x i := by
  have m : (clock b n).tap (w.i+2)=w.stage.j+↑(span (kind w.stage.g)) := by
    rw [h.taps.2,Stage.j,Stage.l,mouth,Int.sub_add_cancel]
  dsimp only
  rw [m]
  exact ⟨h.saved.gate.permit,h.saved.gate.swapped.permit,
    fun i l => CyclicScan.Duet.change.other _ _ _ l⟩

end Wired

theorem missed (j n : Nat) (l : j≤n) :
    let s := trial false j
    let c := (ready false n).c
    let d := s.stage.j-31
    result c s s.stage.j=true ∧ edited c s s.stage.j=false ∧
    (∀t≤72, ¬hit (run (result c s) t) d) ∧
    Queue.Tower.Sentry.Canal.First (edited c s) d 72 ∧
    Packet.Has (run (edited c s) 72) (d+1) 16 0xadb := by
  obtain ⟨a,e,p,q⟩ := (preserved false j n l).response
  exact ⟨a,e,p.1 rfl,q.2 rfl⟩

theorem inactive (j n : Nat) (l : j≤n) :
    let s := trial true j
    let c := (ready true n).c
    let d := s.stage.j-31
    (∀t≤72, ¬hit (run (result c s) t) d) ∧
    (∀t≤72, ¬hit (run (edited c s) t) d) := by
  obtain ⟨_,_,p,q⟩ := (preserved true j n l).response
  exact ⟨p.1 rfl,q.1 rfl⟩

end Rule30.QueueVeto.Delivery
