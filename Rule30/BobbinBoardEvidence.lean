import Rule30.BobbinBoardInside
import Rule30.BobbinBoardSharp

/-! Realize both bounds on actual installations. The larger
offset on the full write is essential for this generated pair. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.BoardTail.Sharp
open HiddenTile.Ivy.Fifo (Word line)
open QueueVeto.Compare (Board)
open Rotor.Front.Pair.Compass
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
set_option Elab.async false

def twin (b : Bool) : Board := ⟨[(b,true)],82,25,9*2^25,by decide +revert⟩
def lone : Board := ⟨[],18,31,2^29,by decide⟩

theorem selector (b : Bool) : (twin b).good=b := by cases b <;> rfl

theorem matched (b : Bool) : (twin b).Matches (switch b) := by
  have f := atTest b
  refine ⟨?_,?_,?_⟩
  · intro i l h
    change i<83 at l
    have z := Bobbin.blank (switch b) i (82-i) h
    rw [Nat.add_sub_of_le (by omega),f] at z
    contradiction
  · rw [selector]
    exact ⟨_,f⟩
  change (line source (switch b) 82).length≤25
  rw [f,(sizes b).2]
  exact Nat.le_refl _

theorem certified (b : Bool) : (twin b).Witness (switch b) := by
  apply BoardBound.criterion.mpr
  refine ⟨matched b,?_,?_⟩
  · rintro ⟨i,h⟩
    rw [selector]
    cases b
    · exact (negative i h).elim
    rfl
  intro g
  rw [selector] at g
  subst b
  exact (positive _).mpr (by rw [BoardBound.horizonAt,BoardBound.feasible];decide)

theorem generatedSharp :
    (twin true).Witness (switch true) ∧ (twin false).Witness (switch false) ∧
    (switch true).length≤(twin true).index ∧
    (twin true).trigger+72<Board.commandAt (switch true) 83 ∧
    (BoardBound.tail (twin true) (switch true)).length=5 ∧
    Watched.Control.First (twin true).row (twin true).due ∧
    ¬Watched.alarm.eventually (twin false).row := by
  refine ⟨certified _,certified _,by decide,?_,congrArg List.length five,
    (twin true).report rfl,fun h => Bool.noConfusion ((twin false).decision.mp h)⟩
  apply BoardBound.inside (matched true) _ (by decide)
  change (line source (switch true) 83).length=29
  rw [after]
  rfl

theorem literalSharp :
    lone.Witness literal ∧ lone.trigger+72<Board.commandAt literal 19 ∧
    (BoardBound.tail lone literal).length=6 ∧ Watched.Control.First lone.row lone.due := by
  have m : lone.Matches literal := by
    refine ⟨?_,⟨_,rfl⟩,by decide⟩
    intro i l z
    have := (initial i).mp z
    change i<19 at l
    omega
  refine ⟨BoardBound.criterion.mpr ⟨m,fun _ => rfl,fun _ => (initial _).mpr (by rw [BoardBound.horizonAt,BoardBound.feasible];decide)⟩,
    ?_,congrArg List.length six,lone.report rfl⟩
  exact m.inTime rfl (by decide) (by decide) (by decide)

end Rule30.ForwardLoom.Bobbin.Fifo.BoardTail.Sharp
