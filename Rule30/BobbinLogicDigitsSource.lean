import Rule30.BobbinLogicDigitsRun

/-! Exact simulation through an arbitrary preselected command budget.
Each 110-sweep return records the whole current source tape. An extra
110 sweeps test exhaustion at the budget. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Quinary
open HiddenTile.Ivy.Fifo (Word line tick)
set_option Elab.async false

/-- The source input is used only to fill the two unary fields. -/
def input (p : CTS.Program) (k : Nat) (w : Word) :=
  Spool.input (eval w (job p 0 k))

def snapshot (p : CTS.Program) (k : Nat) (w : Word) (j : Nat) :=
  Spool.tape (input p k w) (110*j)

theorem run (p : CTS.Program) (k : Nat) (w : Word) (j : Nat) (e : j ≤ k) :
    snapshot p k w j = state p w j (k-j) := by
  rw [snapshot,input,Spool.launch]
  have h := many p w 0 j (k-j)
  rw [Nat.add_sub_of_le e,Nat.zero_add] at h
  exact h

theorem milestone (p : CTS.Program) (k : Nat) (w : Word) (j : Nat) (e : j ≤ k) :
    ∃ u, snapshot p k w j = ⟨4,image (line p w j) u⟩ := by
  rw [run p k w j e]
  exact image_at ..

theorem faithful (p : CTS.Program) (k : Nat) (w : Word) (j : Nat) (e : j ≤ k) (v : Word) :
    (∃ u, (snapshot p k w j).ones = image v u) ↔ v = line p w j := by
  obtain ⟨a,h⟩ := milestone p k w j e
  rw [h]
  constructor
  · rintro ⟨u,g⟩
    exact (unique g.symm).1
  rintro rfl
  exact ⟨a,rfl⟩

theorem last (p : CTS.Program) (k : Nat) (w : Word) :
    snapshot p k w (k+1) = ⟨4,if line p w k = [] then [] else [0]⟩ := by
  have h := run p k w k (Nat.le_refl _)
  rw [snapshot,input,Spool.launch,Nat.sub_self] at h
  rw [snapshot,input,Spool.launch,Nat.mul_succ,turns.add,h,finish]

theorem exhaustion (p : CTS.Program) (k : Nat) (w : Word) :
    (∃ i, line source (input p k w) i = []) ↔ line p w k = [] := by
  rw [halt,Depth.drop _ (2+110*(k+1)),←exact]
  have a := last p k w
  rw [snapshot,Spool.tape] at a
  rw [a]
  split
  · exact iff_of_true ⟨0,rfl⟩ (by assumption)
  · have h : Reel.chosen false ⟨4,[0]⟩ := by decide
    rw [h.verdict]
    simp_all

theorem bounded (p : CTS.Program) (k : Nat) (w : Word) :
    (∃ i, line source (input p k w) i = []) ↔ ∃ j ≤ k, line p w j = [] := by
  rw [exhaustion]
  constructor
  · exact fun h => ⟨k,Nat.le_refl _,h⟩
  rintro ⟨j,h,e⟩
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction t with
  | zero => exact e
  | succ t ih => rw [Nat.add_succ,tick,ih]; rfl

theorem growth (p : CTS.Program) (k : Nat) (w : Word) (e : line p w k ≠ []) (i : Nat) :
    (Spool.tape (input p k w) (110*(k+1)+3*i)).ones.length = 1+i := by
  have h := last p k w
  rw [snapshot,input,Spool.launch,if_neg e] at h
  rw [input,Spool.launch,turns.add,h,Reel.increments (w:=[0]) rfl,
    show Reel.count [0] = 1 by rfl,Nat.mul_one]
  rfl

theorem budgets (p : CTS.Program) (w : Word) :
    (∃ k i, line source (input p k w) i = []) ↔
    Halts CTS.next CTS.halted (CTS.initial p w) := by
  change (∃ k i, line source (input p k w) i = []) ↔ ∃ k, line p w k = []
  exact exists_congr (fun k => exhaustion p k w)

end Rule30.ForwardLoom.Bobbin.Fifo.Quinary
