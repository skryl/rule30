import Rule30.BobbinLaceCode

namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace
open HiddenTile.Ivy.Fifo (Word line)
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000
set_option Elab.async false

/-! Every order of mismatch survives. Equal pairs disappear. -/
variable (u : Pairs)

theorem residues : turns (scan 0 (start u)) 3=⟨4,u.flatMap later⟩ := by
  rw [start,turns,transduction,firstPasses]
  exact third u

theorem matched : u.flatMap later=[] ↔ same u := by
  induction u with
  | nil => exact iff_of_true rfl rfl
  | cons x xs ih =>
    have e : later x=[] ↔ x.1=x.2 := by
      obtain ⟨a,b⟩ := x
      cases a <;> cases b <;> decide
    rw [List.flatMap_cons,List.append_eq_nil_iff,e,ih,same,same,
      List.map_cons,List.map_cons,List.cons.injEq]

theorem safe (x : Letter) : ∀ r ∈ later x, r≠3 := by
  obtain ⟨a,b⟩ := x
  cases a <;> cases b <;> simp [later] <;> decide

theorem mismatch (h : ¬same u) : Depth.Open (u.flatMap later) := by
  refine ⟨fun e => h ((matched u).mp e),?_⟩
  intro r p
  obtain ⟨x,_,g⟩ := List.mem_flatMap.mp p
  exact safe x r g

theorem equality : (∃ t,line source (start u) t=[]) ↔ same u := by
  rw [halt,Depth.drop _ 3,residues]
  constructor
  · rintro ⟨n,h⟩
    by_cases e : same u
    · exact e
    exact (Depth.survives _ (mismatch u e) n h).elim
  intro e
  exact ⟨0,(matched u).mpr e⟩

theorem never (h : ¬same u) (t : Nat) : line source (start u) t≠[] :=
  fun e => h ((equality u).mp ⟨t,e⟩)

end Rule30.ForwardLoom.Bobbin.Fifo.Lace
