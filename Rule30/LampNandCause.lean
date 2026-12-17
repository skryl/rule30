import Rule30.LampNandSignal

/-!
Physical provenance. A report refers to site four of that very round.
For a low report even the earlier source cell is decisive. Flipping it
alone changes the four-tick capture and both copies of the result.
The flip occurs only in the counterfactual test.
-/
namespace Rule30.Quick.LampNand
set_option Elab.async false

/-- The initial data bit, its physical path and the following gate. -/
def Relay (b : Bool) (u : Row) : Prop :=
  u 4 = b ∧ Sends u ∧ (gate b).fires (run u 7)

theorem relay {x : Nat} (h : Ready x) {b : Bool} (d : transferOf b x = true) :
    Relay b (row x) := by
  rw [transferOf,Bool.and_eq_true,beq_iff_eq] at d
  have s := h.sends d.1
  refine ⟨d.2,s,?_⟩
  have a := (s.2.2.2.2 b).2.1
  have c : run (row x) 4 2 = b := s.1.trans d.2
  have p : put (run (row x) 4) b = run (row x) 4 := by
    funext i
    by_cases hi : i=2
    · subst i
      simp [put,c]
    simp [put,hi]
  rw [p,←run_add] at a
  exact a

/-- A comparison copy reverses just the source cell. -/
def flip (u : Row) : Row := fun i => if i=4 then !u 4 else u i

theorem flip_row (x : Nat) : flip (row x) = row (x ^^^ 8) := by
  funext j
  by_cases neg : j≤0
  · rw [flip,if_neg (by omega),row,left _ _ neg,left _ _ neg]
  obtain ⟨i,rfl⟩ : ∃ i : Nat, j=1+↑i := ⟨(j-1).toNat,by omega⟩
  rw [flip,row,right,right,Nat.testBit_xor,show 8=2^3 by decide,Nat.testBit_two_pow]
  by_cases hi : i=3
  · subst i
    rw [if_pos (by decide)]
    change (!x.testBit 3) = _
    simp
  rw [if_neg (by omega)]
  simp [hi,Ne.symm hi]

theorem alternative {x : Nat} (h : Ready x) (d : transferOf false x = true) :
    Relay true (flip (row x)) := by
  rw [flip_row]
  apply relay
  · unfold Ready
    simp only [Nat.testBit_xor, show (8:Nat).testBit 1 = false by decide,
      show (8:Nat).testBit 0 = false by decide, show (8:Nat).testBit 2 = false by decide,
      Bool.xor_false]
    exact h
  have e := (zero_iff x).mp d
  simp [done,mark,operand,enable] at e
  simp [transferOf,transfer,enable,augend,addend,Nat.testBit_xor,e,
    show (8:Nat).testBit 0 = false by decide,show (8:Nat).testBit 2 = false by decide,
    show (8:Nat).testBit 3 = true by decide]

/-- Every firing of the original alarm has a source that matters. -/
theorem decisive {x : Nat} (h : Ready x) {t : Nat} (p : alarm.fires (run (row x) t)) :
    ∃ n, t = 8*n+7 ∧ Relay false (run (row x) (8*n)) ∧
      Relay true (flip (run (row x) (8*n))) := by
  obtain ⟨n,e,d⟩ := (reports h false t).mp p
  refine ⟨n,e,?_⟩
  rw [h.round]
  exact ⟨relay (h.stable n) d,alternative (h.stable n) d⟩

end Rule30.Quick.LampNand
