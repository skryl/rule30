import Rule30.ForwardLoomTreadle

/-! At all nine possible entrances the phase records the two old
answers, and the last two raw symbols. At the end of the block
the very same representation is available again. -/
namespace Rule30.ForwardLoom.Treadle
open HiddenTile.Holly (Phase data width cost)
open HiddenTile.Holly.Home.Nine

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem entry (q : Four) :
    (data (station q)).testBit 7=q.old ∧ (!(data (station q)).testBit 4)=q.young ∧
      (!(data (station q)).testBit 6)=q.d := by
  cases q
  decide +revert +kernel

theorem update (q : Four) (e : Bool) :
    (data (word q e)).testBit 7=q.fresh e ∧
    (!(data (out q e)).testBit 4)=q.answer e ∧
    (!(data (out q e)).testBit 6)=q.fresh e := by
  cases q
  decide +revert +kernel

theorem home (q : Four) (e : Bool) : exec (shift e) (out q e)=station (q.push e) := by
  cases q
  decide +revert +kernel

theorem neutral : ∀b : Bool,∀i : Phase,exec (lights b) i=i := by decide +kernel

theorem next (q : Four) (b e : Bool) : exec (block b e) (station q)=station (q.push e) := by
  rw [block,dist,dist,dist,neutral]
  exact home q e

theorem bounded : ∀i : Phase,slot i<4 := by decide +kernel

def flash (i : Phase) := decide (i=4 ∨ i=3 ∨ i=0 ∨ i=6)

theorem high (q : Four) (e : Bool) : flash (out q e)=q.answer e := by
  cases q
  decide +revert +kernel

theorem change (b : Bool) (i : Phase) (j : Fin 4) :
    active (opcode (lights b)[j.val]!) (exec ((lights b).take j.val) i) ↔
      b=true ∧ flash i=true ∧ j.val=slot i := by
  decide +revert +kernel

theorem clear (b e : Bool) (j : Fin 29) :
    (j.val<15 ∨ 19≤j.val) → cost (opcode (block b e)[j.val]!).pre<5 := by
  decide +revert +kernel

end Rule30.ForwardLoom.Treadle
