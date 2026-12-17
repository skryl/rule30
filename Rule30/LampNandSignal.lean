import Rule30.LampNandBudget

/-!
The pattern 1101 on sites 1 through 4 identifies transfers of one,
while the original gate at sites 0 through 2 identifies transfers of
zero. Each test is local in a single row, with no phase input.
-/
namespace Rule30.Quick.LampNand
set_option Elab.async false

def lit : Detector := ⟨1,[true,true,false,true],by decide⟩
def signal (b : Bool) := if b then lit else alarm
def delay (b : Bool) : Nat := if b then 0 else 7

theorem lit_iff (u : Row) :
    lit.fires u ↔ u 1 = true ∧ u 2 = true ∧ u 3 = false ∧ u 4 = true := by
  constructor
  · intro h
    exact ⟨h ⟨0,by decide⟩,h ⟨1,by decide⟩,h ⟨2,by decide⟩,h ⟨3,by decide⟩⟩
  rintro ⟨a,b,c,d⟩ ⟨i,hi⟩
  change i<4 at hi
  match i with
  | 0 => exact a
  | 1 => exact b
  | 2 => exact c
  | 3 => exact d
  | _+4 => omega

/-- When site zero is high the next row cannot even start with 110. -/
theorem excludes (u : Row) (h : u 0 = true) : ¬lit.fires (step u) := by
  intro p
  obtain ⟨a,b,c,_⟩ := (lit_iff _).mp p
  change localRule (u 0) (u 1) (u 2) = true at a
  change localRule (u 1) (u 2) (u 3) = true at b
  change localRule (u 2) (u 3) (u 4) = false at c
  simp [localRule,h] at a
  simp [localRule,a] at b
  simp [localRule,a,b] at c

theorem zero_iff (x : Nat) : transferOf false x = true ↔ done x := by
  cases e : x.testBit 3 <;>
    simp [transferOf,transfer,enable,augend,addend,done,mark,operand,e,and_assoc]

theorem one_iff {x : Nat} (h : Ready x) : lit.fires (row x) ↔ transferOf true x = true := by
  rw [lit_iff]
  change x.testBit 0 = true ∧ x.testBit 1 = true ∧ x.testBit 2 = false ∧
    x.testBit 3 = true ↔ _
  cases e : x.testBit 3 <;>
    simp [transferOf,transfer,enable,augend,addend,h.1,e,and_assoc]

theorem reports {x : Nat} (h : Ready x) (b : Bool) (t : Nat) :
    (signal b).fires (run (row x) t) ↔
    ∃ n, t = 8*n + delay b ∧ transferOf b (word x n) = true := by
  cases b
  · simp only [zero_iff]
    exact h.reports _
  change lit.fires (run (row x) t) ↔ ∃ n, t = 8*n + 0 ∧ _
  constructor
  · intro p
    by_cases z : t%8=0
    · have e : t=8*(t/8) := by omega
      refine ⟨t/8,by omega,(one_iff (h.stable _)).mp ?_⟩
      rw [←h.round,←e]
      exact p
    have c : run (row x) (8*(t/8)+(t%8-1)) 0=true := by
      rw [h.phase _ _ (by omega),center,clock]
      simp only [decide_eq_true_eq]
      omega
    rw [show t=8*(t/8)+(t%8-1)+1 by omega,run] at p
    exact False.elim (excludes _ c p)
  rintro ⟨n,rfl,a⟩
  rw [Nat.add_zero,h.round]
  exact (one_iff (h.stable _)).mpr a

end Rule30.Quick.LampNand
