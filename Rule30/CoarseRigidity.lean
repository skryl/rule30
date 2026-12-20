import Rule30.CoarseStability

/-! Exact coarse graining of each left-permutive nonlinear
elementary rule is rigid for any output alphabet, positive time,
and signed drift. -/
namespace Rule30.Coarse
open Arithmetic (Tape Transform Signal Agree Unitriangular iterate iterate_add)
open BlockTrace (Local Blind SameAt window)
open Controlled (put put_here put_other)

variable {α : Type} {m n p t i j k : Nat} {d : Tape → α} {x y z : Tape}

variable {g : Corner} {s : Int}

theorem Determines.east (h : Determines (left g) (m+1) p s d)
    (hp : 0<p) (loc : Local (m+1) d) (b : Blind d m) :
    ∃x y,d x=d y ∧ x 0≠y 0 := by
  have pos : 0<p*(m+1)*1 := Nat.mul_pos (Nat.mul_pos hp (by omega)) (by omega)
  obtain ⟨z,e⟩ := exposed g (p*(m+1)*1-1)
  rw [Nat.sub_add_cancel pos] at e
  refine ⟨_,_,h.aligned (neighbor loc b z (fun _ => false)) 1,?_⟩
  intro eq
  rw [response,eq,Bool.xor_self] at e
  contradiction

def Rigid (f : Rule) : Prop :=
  ∀ ⦃α : Type⦄ ⦃m p : Nat⦄ ⦃s : Int⦄ ⦃d : Tape → α⦄, 0<p → Local m d →
    Determines f m p s d →
    (∀x y,d x=d y) ∨ (∀x y,d x=d y → Agree m x y)

theorem left_rigid (g : Corner) : Rigid (left g) := by
  intro α m p s d hp loc h
  cases m with
  | zero => exact Or.inr fun _ _ _ _ l => nomatch l
  | succ m =>
    have r := h.stable (by omega) hp loc
    by_cases c : ∀x y,d x=d y
    · exact Or.inl c
    right
    intro x y eq
    apply Classical.byContradiction
    intro ne
    obtain ⟨u,v,a,e⟩ := h.east hp loc (r.west eq ne)
    exact c (r.collapse a e)

end Rule30.Coarse
