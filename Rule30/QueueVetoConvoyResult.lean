import Rule30.QueueVetoConvoyBand

/-! One fixed rule table. Every test reads exactly the same three
positions, starting at the second one of a generated Siren flag.
Earlier failures and the later success differ in a generated symbol.
The installer still prepares a finite schedule of local stations. -/
namespace Rule30.QueueVeto.Convoy
open Rotor.Front.Pair.Compass hiding after
open Queue.Tower.Sentry.Canal hiding First
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Siren (packet Tape Cell plain after)
set_option maxRecDepth 8192
open Delivery (flight kind toe mouth duration wait span Passage Ready value
  Stock response switch)
open CyclicScan
open Repetition (Failed)
open Watched (alarm)

theorem erased (b : Bool) (n m k : Nat) (v : Word) :
    let w := last b n
    let y := fun i => outgoing b n true (point b n w.t i)
    ¬parse (clock b n) m y k ((!b)::v)=true := by
  let w := last b n
  have d := (Queue.Binary.reaches (epoch b n) (active b n w.i)).2.1
  change (clock b n).E+stamp b n w.i=age w.i (current b n w.i).tape at d
  obtain ⟨u,e⟩ := uniform b n (n+1) (by omega)
  change (current b n w.i).tape=_ at e
  rw [e] at d
  apply Queue.Binary.noHead d
  have f : (clock b n).tap (w.i+1)=w.r := (aligned b n (n+1) (by omega)).rays.1
  have p (j : Int) : run (row b n) w.t (point b n w.t j)=
      (clock b n).row (stamp b n w.i) j := by
    have v : w.t=tick b n w.i := schedule b n (n+1) (by omega)
    rw [v,moving]
  rw [f]
  constructor
  · change outgoing b n true (point b n w.t w.r)≠_
    rw [outgoing,Duet.change.bit,p,Bool.xor_true];simp [w]
  intro i h
  change outgoing b n true (point b n w.t i)=_
  rw [outgoing,Duet.change.other _ _ _ (by unfold point;unfold w at *;omega),p]

theorem drops (n j : Nat) (l : j≤n) :
    let w := trial false n j
    let c := clock false n
    let x := c.row (stamp false n w.i)
    let d := testAt false n w
    (∃ u,(current false n (batchAt n j)).tape=
      Siren.flag++Siren.letter (some true)++Siren.render u) ∧
    x (c.tap (w.i+1))=true ∧ x (c.tap (w.i+2))=false ∧ x (c.tap (w.i+3))=true ∧
    w.atWire+72<tick false n (w.i+1) ∧ w.atWire+72<(last false n).t ∧
    (∀t≤72, ¬hit (run (row false n) (w.atWire+t)) d) ∧
    hit (run (lifted false n w) (wait (kind w.g)+72)) d ∧
    Packet.Has (run (lifted false n w) (wait (kind w.g)+72)) (d+1) 16 0xadb := by
  have g := genuine n j (by omega)
  have q := (launch false n j (by omega)).2
  rw [decide_eq_true l] at g
  rw [control,decide_eq_true l] at q
  exact ⟨g,q.1,q.2.1,q.2.2.1,inTime false n j (by omega),order false n j l,
    blocked n j l⟩

theorem delivers (n : Nat) :
    let w := last false n
    let c := clock false n
    let x := c.row (stamp false n w.i)
    (∃ u,(current false n (batchAt n (n+1))).tape=
      Siren.flag++Siren.letter (some false)++Siren.render u) ∧
    x (c.tap (w.i+1))=true ∧ x (c.tap (w.i+2))=false ∧ x (c.tap (w.i+3))=false ∧
    w.atWire+72<tick false n (w.i+1) ∧
    Watched.Control.First (row false n) (due false n) ∧
    (∀t,¬alarm.fires (diagnostic false n true false t)) ∧
    (∀t,¬alarm.fires (diagnostic false n false true t)) := by
  have g := genuine n (n+1) (by omega)
  have q := (launch false n (n+1) (by omega)).2
  rw [decide_eq_false (by omega)] at g
  rw [control,decide_eq_false (by omega)] at q
  exact ⟨g,q.1,q.2.1,q.2.2.1,inTime false n (n+1) (by omega),report n,
    veto false n true false rfl,veto false n false true rfl⟩

theorem liveQuiet (n : Nat) :
    let w := last true n
    let c := clock true n
    let x := c.row (stamp true n w.i)
    x (c.tap (w.i+1))=false ∧ x (c.tap (w.i+2))=false ∧ x (c.tap (w.i+3))=true ∧
    (∀t,¬alarm.fires (run (row true n) t)) ∧
    (∀t,¬alarm.fires (diagnostic true n true false t)) ∧
    (∀t,¬alarm.fires (diagnostic true n false true t)) ∧
    alarm.fires (diagnostic true n true true (due true n)) := by
  have q := (launch true n (n+1) (by omega)).2
  exact ⟨q.1,q.2.1,q.2.2.1,never n,
    veto true n true false rfl,veto true n false true rfl,(atDate true n true true rfl).1⟩

theorem summary (b : Bool) (n : Nat) :
    let x := (encode n).row (source b n)
    (alarm.eventually x ↔ Halts CTS.next tag.marked (start b n)) ∧
    (alarm.eventually x ↔ ∃i,Siren.Burst (current b n i).tape) ∧
    (Failed (run x) 0 ↔ alarm.eventually x) ∧
    (∀j≤n+1,Aligned (clock b n) (trial b n j)) ∧
    (∀k,live program (input b n) k) :=
  ⟨decision n b,siren n b,(heartbeat n b).trans (decision n b).symm,
    aligned b n,active b n⟩

end Rule30.QueueVeto.Convoy
