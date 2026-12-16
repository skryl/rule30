import Rule30.DoubleTapePentRadixTripleExterior

/-! A one-cell input at the first productive opcode. All other cells
are fixed. The two moves return ordinary CTS successors and one orbit
then uses each freshly written third bit to trigger the next append. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Tag.Head
open Ivy.Fifo (line)

theorem fixedInput : ∃e : Encoding,∀b,e.row [b]=first original b :=
  fixed 60242 4289 (by decide) (by decide)

theorem experiment :
    ∃e : Encoding,
      (∀j,e.row [true] j≠e.row [false] j ↔ j=4289) ∧
      Alarm (e.row [false]) 10260 ∧ Quiet (e.row [true]) ∧
      ∀b,let x := e.row [b]
        Commands.Issued x 4289 (link (link (tapeA issue (Station.deck (stream rules) 1)))) b ∧
        switched.Rel (CTS.initial program [b]) x ∧
        Ready (run x 9295) rules 1 (Queue.input (line program [b] 1)) ∧
        (Halts CTS.next CTS.halted (CTS.initial program [b]) ↔ detector.eventually x) := by
  obtain ⟨e,h⟩ := fixedInput
  refine ⟨e,fun j => ?_,?_,?_,fun b => ?_⟩
  · rw [h,h];exact one _ _
  · rw [h];exact accepted original_live
  · rw [h];exact silent original_live
  rw [h]
  refine ⟨issued original_live b,.inl ⟨_,b,original_live,rfl,rfl⟩,?_,correct original_live b⟩
  cases b <;> exact short original_live _

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Tag.Head
