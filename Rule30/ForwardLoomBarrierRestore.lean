import Rule30.ForwardLoomBarrierParse

/-! Overwrite the whole exterior after each step by its original
unperturbed values. This intervention restores every live data tap
at the true first marked launch. It cannot reverse the effect of
changing the earlier posting pin. -/
namespace Rule30.SparseTag.Posting
open ForwardLoom
open Scale (detector)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state elapsed)
open Offset (raw)

variable (d m n : Nat) (b : Bool) {i : Nat}

def corrected := Barrier.restore (fence d m n) (published d m n b) (edit d m n b)

def correctedRow (k : Nat) : Row := fun r =>
  let t := Record.stamp (raw (d+1) m n b) k
  corrected d m n b (t-(station d m n).ticks) (r+↑t)

theorem sustained :
    (∃ t,detector.fires (corrected d m n b t)) ↔ m+(!b).toNat≠n+1 := by
  unfold corrected
  exact (Barrier.repeated ((station d m n).tested (entry d m n b))
    (Int.le_refl _)).trans (intervention d m n b)

theorem correctedBand (h : Mark (state program (raw (d+1) m n b) i))
    (a : Couple.Path target (raw (d+1) m n b) i) :
    let c := clock d m n b
    let w := raw (d+1) m n b
    let k := lastAddress i (state program w i).tape
    ∀ r≥c.tap k,correctedRow d m n b i r=c.row (elapsed program w i) r := by
  intro c w k r l
  let t := Record.stamp w i
  let u := (station d m n).ticks
  have e : u<t := timely d m n b h
  have f : fence d m n≤c.tap k+↑t := exterior d m n b h a
  have q : c.row (elapsed program w i) r=run (published d m n b) (t-u) (r+↑t) := by
    rw [published,←run_add,Nat.add_sub_of_le (by change u≤t;omega)]
    unfold t w c
    rw [(trace d m n b).time,Rotor.Front.Pair.Compass.Queue.Fast.Clock.row,
      Ruler.frame,(actual d m n b).1]
  rw [q]
  change Barrier.restore (fence d m n) (published d m n b) (edit d m n b) (t-u) (r+↑t)=_
  rw [show t-u=t-u-1+1 by omega]
  exact (Barrier.restored ..).2 _ _ (by omega)

theorem correctedTap (h : Mark (state program (raw (d+1) m n b) i))
    (a : Couple.Path target (raw (d+1) m n b) i) :
    let c := clock d m n b
    let w := raw (d+1) m n b
    ∀ j<(state program w i).tape.length,
      correctedRow d m n b i (c.tap (3*(i+j)+1))=c.row (elapsed program w i) (c.tap (3*(i+j)+1)) := by
  intro c w j l
  have q : 3*(i+j)+1≤lastAddress i (state program w i).tape := by unfold lastAddress;omega
  apply correctedBand d m n b h a
  rcases Nat.lt_or_eq_of_le q with t|t
  · exact Int.le_of_lt (c.decreasing t)
  rw [t];exact Int.le_refl _

end Rule30.SparseTag.Posting
