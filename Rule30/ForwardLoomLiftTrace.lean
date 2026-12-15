import Rule30.ForwardLoomLiftResult

/-! Remove the time offset to recover the subsequent source
trace. The raw Queue and detector still occupy the same orbit. -/
namespace Rule30.SparseTag.Lift
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (silent)
open ForwardLoom.Scale (detector)
open Focus.Path (state elapsed)
open Books (charge)

variable (d : Nat) (xs : Line) (b : Bool)

theorem recover (i : Nat) :
    state program (raw d xs b) (joint d xs+i)=
      state program (Books.raw xs b) (Books.size xs+i) := by
  have a : state program (raw d xs b) (joint d xs)=atPhase 0 (stream (Books.line xs b)) :=
    (arrived d xs b).1
  rw [state,state,Focus.Path.plus,Focus.Path.plus,
    ←state,←state,a,Books.writes]

theorem perpetual (h : charge xs=0) (i : Nat) :
    ¬CTS.halted (state program (raw d xs false) i) := by
  by_cases l : i<joint d xs
  · exact (path d xs false).live _ (by unfold index;omega)
  rw [show i=joint d xs+(i-joint d xs) by omega,recover]
  exact Books.perpetual _ h _

theorem steady (i : Nat) (a : Couple.Path target (raw d xs b) i) :
    ¬CTS.halted (state program (raw d xs b) i) := by
  by_cases h : charge xs≠0 ∨ b=true
  · obtain ⟨j,e⟩ := (source ..).mpr h
    intro f
    by_cases l : j<i
    · exact (a _ l).2 e
    rw [show j=i+(j-i) by omega,Focus.Path.plus] at e
    exact silent (p:=target) f _ e
  have g : charge xs=0 := Classical.byContradiction fun z => h (.inl z)
  have r : b=false := Bool.eq_false_iff.mpr (fun z => h (.inr z))
  rw [r]
  exact perpetual _ _ g _

theorem trace : Record.Trace (raw d xs b) (clock d xs b) := by
  have h := detects d xs b
  rw [encoded] at h
  refine ⟨loaded ..,rfl,rfl,steady _ _ _,?_,h⟩
  intro t l
  rw [length] at l
  exact (actual d xs b).2.2.2 _ (by omega)

theorem initialized :
    Record.simulation.Rel (CTS.initial program (raw d xs b)) (code.row (raw d xs b)) := by
  rw [encoded,←(actual d xs b).1]
  exact (trace d xs b).initial

theorem onTime :
    Record.stamp (raw d xs true) (index d xs)=(station d xs).ticks := by
  rw [(trace d xs true).time,←ageEq]
  rfl

end Rule30.SparseTag.Lift
