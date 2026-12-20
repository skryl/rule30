import Rule30.CoarseMirror

/-!
The sixteen nonlinear elementary rules permutive at an outer
input. The numeric identification checks the eight entries of
each local rule using Wolfram's neighborhood numbering.
-/
namespace Rule30.Coarse
open Arithmetic (Tape Transform Signal Agree Unitriangular iterate iterate_add)
open BlockTrace (Local Blind SameAt window)
open Controlled (put put_here put_other)

variable {α : Type} {m n p t i j k : Nat} {d : Tape → α} {x y z : Tape}

def wolfram (n : Nat) : Rule := fun a b c =>
  n.testBit (4*a.toNat+2*b.toNat+c.toNat)

def sixteen : List Nat :=
  [30,45,75,86,89,101,106,120,135,149,154,166,169,180,210,225]

private theorem by_table {n : Nat} (g : Corner)
    (e : ∀a b c,wolfram n a b c=left g a b c) : Rigid (wolfram n) := by
  rw [show wolfram n=left g by funext a b c;exact e a b c]
  exact left_rigid g

private theorem reflected {n : Nat} (g : Corner)
    (e : ∀a b c,wolfram n a b c=mirror (left g) a b c) : Rigid (wolfram n) := by
  rw [show wolfram n=mirror (left g) by funext a b c;exact e a b c]
  exact (left_rigid g).mirror_rule

theorem all_sixteen {n : Nat} (h : n ∈ sixteen) : Rigid (wolfram n) := by
  simp only [sixteen,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact by_table ⟨false,false,true⟩ (by decide)  -- 30
  · exact by_table ⟨false,true,true⟩ (by decide)  -- 45
  · exact by_table ⟨true,false,true⟩ (by decide)  -- 75
  · exact reflected ⟨false,false,true⟩ (by decide)  -- 86
  · exact reflected ⟨true,false,true⟩ (by decide)  -- 89
  · exact reflected ⟨false,true,true⟩ (by decide)  -- 101
  · exact reflected ⟨true,true,false⟩ (by decide)  -- 106
  · exact by_table ⟨true,true,false⟩ (by decide)  -- 120
  · exact by_table ⟨true,true,true⟩ (by decide)  -- 135
  · exact reflected ⟨true,true,true⟩ (by decide)  -- 149
  · exact reflected ⟨false,true,false⟩ (by decide)  -- 154
  · exact reflected ⟨true,false,false⟩ (by decide)  -- 166
  · exact reflected ⟨false,false,false⟩ (by decide)  -- 169
  · exact by_table ⟨true,false,false⟩ (by decide)  -- 180
  · exact by_table ⟨false,true,false⟩ (by decide)  -- 210
  · exact by_table ⟨false,false,false⟩ (by decide)  -- 225

/-- Any total aligned block label that evolves deterministically
after a positive number of steps, even with arbitrary signed drift,
is either constant or injective on the full block alphabet. -/
theorem dichotomy {n : Nat} (rule : n ∈ sixteen) {s : Int}
    (hp : 0<p) (loc : Local m d) (h : Determines (wolfram n) m p s d) :
    (∀x y,d x=d y) ∨ (∀x y,d x=d y → Agree m x y) :=
  all_sixteen rule hp loc h

theorem thirty : wolfram 30=localRule := by
  funext a b c
  cases a <;> cases b <;> cases c <;> rfl

end Rule30.Coarse
