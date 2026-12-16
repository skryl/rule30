import Rule30.TrackLyricCycle
import Rule30.TrackLyricObstruction
import Rule30.PentaTollEastStrikeGridCausality

/-! Conditional obstruction for the literal layout with no work bits
and the editable Latch payload 010. The four pickup computations are
external replay evidence. The source cycles, the implication for all
sixteen masks and the timing obstruction are kernel statements. -/
namespace Rule30.TrackLyric.Witness
open HiddenTile.Ivy.Fifo (Word line)
open Penta.Toll.East
open StrikePort (Digit)
open StrikeGrid (lyric)
open StrikeGrid.Filter (Mask receiver)
set_option Elab.async false
set_option maxHeartbeats 900000
set_option maxRecDepth 1500

/-- Indexed in pickup digit order 01, 11, 00, 10. -/
def tape (i : Digit) :=
  let b := decide (i=0 ∨ i=3)
  Cycle.tape b b b (decide (i=1 ∨ i=3))

def demo (i : Digit) := Sender.patch (tape i) []

theorem nonshort (i : Digit) (k : Nat) :
    23≤(line Cycle.program (tape i) k).length :=
  Cycle.never _ _ _ _ k

def Replay := ∀i : Digit, StrikeGrid.Filter.input (lyric.row (demo i)) 5=i

def negative (u : Word) :=
  ∃i : Digit,u=demo i ∧ ∀k,23≤(line Cycle.program (tape i) k).length

theorem fails (replay : Replay) (m : Mask) :
    (∀u t,¬Penta.Toll.East.StrikeGrid.single ((receiver m).row u) t) ∨
    ∃u,negative u ∧ Penta.Toll.East.StrikeGrid.single ((receiver m).row u) (524288*5+70515) :=
  StrikeGrid.Filter.obstruction negative (fun i =>
    ⟨demo i,⟨i,rfl,nonshort i⟩,replay i⟩) m

theorem hit (replay : Replay) : Sender.pickup (lyric.row (demo 3)) 5 := by
  have same := replay 3
  have yes : ∀a b,StrikePort.digit a b=3 → a=true ∧ b=false := by decide +kernel
  exact yes _ _ same

theorem startup (h : Sender.pickup (lyric.row (demo 3)) 5) :
    Penta.Toll.East.StrikeGrid.single (lyric.row (demo 3)) (524288*5+70515) ∧
      ∀keep delay,¬Sender.Traffic Cycle.program (lyric.row (demo 3))
        (tape 3).length 0 keep delay := by
  refine ⟨(StrikeGrid.oneSite _ _).mpr ⟨5,rfl,by decide,h⟩,?_⟩
  intro keep delay law
  have q : TrackDuet.Ongoing Cycle.program (tape 3) := by
    intro k y
    have := nonshort 3 k
    rw [y,List.length_nil] at this
    omega
  apply (Sender.startup q (aux:=fun _ => []) (keep:=keep) (delay:=delay) ?_)
  · rw [Sender.rowEq]
    exact h
  rw [Sender.rowEq]
  exact law

end Rule30.TrackLyric.Witness
