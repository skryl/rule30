import Rule30.MotorLoopFirst

/-! A short launch with both successful intermediate symbols, including a
second visit to the rarer one. All 23 returns share a single orbit. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop

private theorem pattern : ∀ i : Fin 24,
    symbol (middle (state 0x4af0 i.val)) =
      if i.val=23 then 93 else if i.val=1 ∨ i.val=7 then 5 else 53 := by
  decide +kernel

theorem returns23 : runs 0x4af0 23 ∧ enabled (state 0x4af0 23)=false := by
  constructor
  · intro i hi
    have c := pattern ⟨i,by omega⟩
    dsimp only at c
    rw [if_neg (by omega : i≠23)] at c
    rw [enabled,c]
    split <;> rfl
  have c := pattern ⟨23,by decide⟩
  change symbol (middle (state 0x4af0 23))=93 at c
  rw [enabled,c];rfl

theorem both_symbols {i : Nat} (hi : i<23) :
    let x := start 19 0x4af0
    run x (22*i+11) (109+2*↑i)=decide (i≠1 ∧ i≠7) := by
  have short : runs 0x4af0 i := fun k hk => returns23.1 _ (by omega)
  have c := pattern ⟨i,by omega⟩
  dsimp only at c
  rw [if_neg (by omega : i≠23)] at c
  dsimp only
  rw [run_add,(orbit (j:=19) (by decide) short).1,
      show (109:Int)+2*↑i=19+2*↑i+85+↑(5:Nat) by omega,code_cell _ _ (by decide),c]
  split
  · rename_i h
    exact (decide_eq_false (by omega : ¬(i≠1 ∧ i≠7))).symm
  · rename_i h
    exact (decide_eq_true (by omega : i≠1 ∧ i≠7)).symm

theorem sample :
    let x := start 19 0x4af0
    run x 506=start 65 (state 0x4af0 23) ∧
    (∀ t<506, ¬reports (run x t)) ∧
    ¬∃ y, run x 528=start 67 y := by
  obtain ⟨r,q⟩ := orbit (j:=19) (by decide) returns23.1
  refine ⟨r,q,?_⟩
  rw [show (528:Nat)=22*23+22 by rfl,run_add,r]
  have z := (cycle_iff 65 (state 0x4af0 23)).mp
  rw [returns23.2] at z
  exact fun h => Bool.false_ne_true (z h)

end Rule30.Quick.Seven.Library.Steer.Motor.Loop
