import Rule30.ForwardLoomRatioSensor
import Rule30.ForwardLoomRatioLanguage

/-! No bypass. The raw moving data tap decides every input.
No regular language separates the positives and negatives even
after restricting the scale to multiples of any fixed power. -/
namespace Rule30.SparseTag.Ratio
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Ring.Peak.Color (regular)
open ForwardLoom.Scale (detector)
open ForwardLoom.Balance (Station)
open ForwardLoom.Escort (Gate)
open ForwardLoom.Weave (score)

variable (n : Nat) (b : Bool)

theorem answer : (station n).answer (entry n b)=b := by
  rw [Gate.answer,literal,received];simp

theorem result : detector.eventually (start n b) ↔ b=true := by
  rw [start,Station.heard,answer]
  change ForwardLoom.Weave.score [some true] b≠0 ↔ _
  cases b <;> decide

theorem intervention : detector.eventually (edit n b) ↔ b=false := by
  rw [edit,Station.reversed,answer]
  change ForwardLoom.Weave.score [some true] (!b)≠0 ↔ _
  cases b <;> decide

theorem detects :
    detector.eventually (code.row (raw n b)) ↔ Reaches (CTS.initial program (raw n b)) := by
  rw [encoded,result,source]

theorem inseparable {L : Bits → Prop} (d : Nat)
    (h : ∀m,2^d∣m+1 → ∀u,L (raw m u) ↔ detector.eventually (code.row (raw m u))) :
    ¬regular L := by
  apply nonregular (2^d) (Nat.two_pow_pos _)
  intro m l u
  rw [h m l,encoded,result]

theorem trace : Record.Trace (raw n b) (clock n b) := by
  have h := detects n b
  rw [encoded,←(actual n b).1] at h
  refine ⟨loaded n b,rfl,rfl,?_,?_,h⟩
  · intro j u
    cases b
    · exact Depth.perpetual (2*(n+1)) j
    exact Depth.steady (3*(n+1)) (n+1) false j u
  intro t l
  rw [length] at l
  exact (actual n b).2.2.2 _ (by omega)

theorem initialized :
    Record.simulation.Rel (CTS.initial program (raw n b)) (code.row (raw n b)) := by
  rw [encoded,←(actual n b).1]
  exact (trace n b).initial

theorem onTime :
    Record.stamp (raw n true) (index n)=(station n).ticks := by
  rw [(trace n true).time,←ageEq]
  rfl

theorem perpetual (i : Nat) :
    ¬CTS.halted (Focus.Path.state program (raw n false) i) ∧
    ¬Mark (Focus.Path.state program (raw n false) i) :=
  ⟨Depth.perpetual (2*(n+1)) i,fun h => Bool.false_ne_true ((source n false).mp ⟨i,h⟩)⟩

end Rule30.SparseTag.Ratio
