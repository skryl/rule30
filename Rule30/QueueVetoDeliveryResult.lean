import Rule30.QueueVetoDeliveryReplay

/-! Genuine repeated Siren contacts. Tests are prepared at a finite
list of positions, with a new local station at each. The common fixed
detector reads every tick including all times between these contacts. -/
namespace Rule30.QueueVeto.Delivery
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal hiding First
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Copper.GuardRetry (program current input tag source)
open Watched (alarm)
open Repetition (Failed)

theorem drops (n : Nat) (j : Nat) (l : j≤n) :
    let c := clock false n
    let w := trial false j
    let d := testAt false n w
    let x := c.row (stamp false (early j))
    (current false (early j-1)).tape=Siren.flag++backlog j ∧
    Wired false n w ∧
    x (c.tap (early j+1))=true ∧ x (c.tap (early j+2))=true ∧
    w.atWire+72<tick false (early j+1) ∧ w.atWire+72<(last false n).t ∧
    (∀t≤72, ¬hit (run (row false n) (w.atWire+t)) d) ∧
    hit (run (lifted false n w) (wait (kind w.stage.g)+72)) d ∧
    Packet.Has (run (lifted false n w) (wait (kind w.stage.g)+72)) (d+1) 16 0xadb := by
  have q := rejected false j n l
  exact ⟨by rw [show early j-1=20+96*j by unfold early;omega];exact packet j,
    q,q.launch.1,q.launch.2.1,openTime false _,order n false j l,blocked n j l⟩

theorem delivers (n : Nat) :
    let c := clock false n
    let w := last false n
    let x := c.row (stamp false (late n))
    (current false (late n-2)).tape=Siren.flag++backlog (n+1) ∧
    Wired false n w ∧
    x (c.tap (late n+1))=true ∧ x (c.tap (late n+2))=false ∧
    w.atWire+72<tick false (late n+1) ∧
    Watched.Control.First (row false n) (due false n) ∧
    (∀t, ¬alarm.fires (diagnostic false n t)) := by
  have q := wired false n
  exact ⟨by rw [show late n-2=20+96*(n+1) by unfold late;omega];exact packet (n+1),
    q,q.launch.1,q.launch.2.1,sendTime false _,report n,veto n⟩

theorem quiet (n : Nat) :
    let c := clock true n
    let w := last true n
    let x := c.row (stamp true (late n))
    Wired true n w ∧ x (c.tap (late n+1))=false ∧ x (c.tap (late n+2))=false ∧
    (∀t, ¬alarm.fires (run (row true n) t)) ∧
    alarm.fires (diagnostic true n (due true n)) ∧
    ∀t<due true n, ¬alarm.fires (diagnostic true n t) := by
  have q := wired true n
  exact ⟨q,q.launch.1,q.launch.2.1,never n,release n⟩

theorem summary (b : Bool) (n : Nat) :
    let x := (encode n).row (source b)
    (alarm.eventually x ↔ Halts CTS.next tag.marked (Copper.GuardRetry.start b)) ∧
    (alarm.eventually x ↔ ∃i,Siren.Burst (current b i).tape) ∧
    (Failed (run x) 0 ↔ alarm.eventually x) ∧
    (∀j≤n,Wired b n (trial b j)) ∧ Wired b n (last b n) :=
  ⟨decision n b,siren n b,(heartbeat n b).trans (decision n b).symm,
    fun j l => rejected b j n l,wired b n⟩

end Rule30.QueueVeto.Delivery
