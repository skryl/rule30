import Rule30.BobbinLaceMarkSimulation

namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace.Mark
open HiddenTile.Ivy.Fifo (Word line)
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000
set_option Elab.async false

/-! The same physical tap at the command and later crossing,
with the true table operation. Edits are diagnostic only. -/
open QueueVeto.Compare (Board)
open Rotor.Front.Pair.Compass hiding after bit
open HiddenTile.Ivy.Fifo (table tick)

variable (u : Pairs) (k : Nat)

theorem writing :
    let i := index u.length
    ∃ v, line source (input u) i=QueueVeto.Compare.same u::v ∧
      line source (input u) (i+1)=if QueueVeto.Compare.same u then v++[false] else v := by
  dsimp only
  obtain ⟨v,h⟩ := head u
  have d : table source (index u.length)=[false] := by
    change birth (phase (index u.length))=_
    rw [show phase (index u.length)=3 by
      apply Fin.ext
      change index u.length%5=3
      unfold index;omega]
    rfl
  refine ⟨v,h,?_⟩
  rw [tick,h,d]
  cases QueueVeto.Compare.same u <;> rfl

theorem selects :
    let i := index u.length
    Stops u ↔ ∃v, line source (input u) i=true::v ∧
      line source (input u) (i+1)=v++[false] := by
  dsimp only
  obtain ⟨v,h,p⟩ := writing u
  rw [Stops,empty,←agrees]
  constructor
  · intro a
    rw [a] at h p
    exact ⟨v,h,p⟩
  rintro ⟨w,r,_⟩
  exact (List.cons.inj (h.symm.trans r)).1

theorem generatedHead :
    let b := board u k
    let w := input u
    let j := index u.length
    let t := Board.commandAt w j
    t<b.opening ∧ b.opening<b.visit ∧ b.visit<b.trigger ∧
    (b.clock w).tap (j+1)=b.pin ∧
    run (row u k) t (b.point t b.pin)=(!QueueVeto.Compare.same u) ∧
    run (row u k) b.visit (b.point b.visit b.pin)=(!QueueVeto.Compare.same u) := by
  have g := matchesAt u k
  have p : Board.commandAt (input u) (index u.length)=(board u k).tick (input u) := g.launch
  dsimp only
  rw [installed,p]
  exact ⟨g.interval.2.1,g.interval.2.2.1,g.interval.2.2.2,
    g.decisionCell.1,g.chain.1,g.chain.2.1⟩

theorem edits :
    let b := board u k
    let w := input u
    let t := b.tick w
    let z := b.before w
    z b.visit (b.point b.visit b.pin)=QueueVeto.Compare.same u ∧
    (∀m j v, ¬Queue.Binary.parse (b.clock w) m (b.view z t) j
      (QueueVeto.Compare.same u::v)=true) ∧
    (∀d, ¬Watched.alarm.fires (b.veto d)) := by
  have g := matchesAt u k
  have e := g.chain.2.2
  rw [Board.bad,Bool.not_not] at e
  exact ⟨e,g.erased,(board u k).suppressed⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Lace.Mark
