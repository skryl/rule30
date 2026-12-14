import Rule30.PacketPeriod

/-!
In a command word the alternatives vary in two disjoint intervals.
The two fields are independent throughout, including the two
single-bit readout positions.
-/
namespace Rule30.Diagonal.Packets
open Forward (options act)

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem variation (i : Fin 228) :
    ((i.val<124 ∨ 182<i.val) →
      (letter 0 i.val = letter 1 i.val ∧ letter 2 i.val = letter 3 i.val)) ∧
    ((i.val<70 ∨ 76<i.val) →
      (letter 0 i.val = letter 2 i.val ∧ letter 1 i.val = letter 3 i.val)) := by
  decide +revert +kernel

theorem fields (x a b : Bool) {i : Nat} (hi : i<228) :
    ((i<124 ∨ 182<i) →
      letter (options x b) i = letter (options a b) i) ∧
    ((i<70 ∨ 76<i) →
      letter (options a x) i = letter (options a b) i) := by
  have v := variation ⟨i,hi⟩
  constructor
  · intro out
    obtain ⟨z,u⟩ := v.1 out
    cases x <;> cases a <;> cases b <;> first | rfl | exact z | exact u | exact z.symm | exact u.symm
  · intro out
    obtain ⟨z,u⟩ := v.2 out
    cases x <;> cases a <;> cases b <;> first | rfl | exact z | exact u | exact z.symm | exact u.symm

end Rule30.Diagonal.Packets
