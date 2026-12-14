import Rule30.TransitTwoFactors

/-!
Reconstruct an action from the two factors, and prove equality
of tables is the same as agreement of both factors and the root.
-/
namespace Rule30.Controlled.Exact.Lift
open Arithmetic

def assemble (n : Nat) (a b : Bool) (u v : Transform) :=
  glue a b u (v ∘ undoAt n u)

variable {n : Nat} {a b : Bool} {s : Phase} {f g u v : Transform}

theorem assembled_tri (n : Nat) (a b : Bool) (l : Unitriangular u) (r : Unitriangular v) :
    Unitriangular (assemble n a b u v) :=
  glue_tri a b l ((l.power _).comp r)

theorem assembled_root (n : Nat) (a b : Bool) (u v : Transform) :
    chi (assemble n a b u v) 0 = a := glue_root _ _ _ _

theorem assembled_left (n : Nat) (a b : Bool) (u v : Transform) :
    factors b (assemble n a b u v) false = u := glue_left _ _ _ _

theorem assembled_right (n : Nat) (a b : Bool) (l : Unitriangular u) (r : Unitriangular v) :
    Same n (factors b (assemble n a b u v) true) v := by
  rw [factors,assemble,glue_left,glue_right]
  exact fun x => r.preserve (undoAt_left l n x)

theorem build_profile (b : Bool) (z : Allowed s a)
    (l : Profile (s.advance false) n u) (r : Profile (s.advance true) n v) :
    Profile s (n+1) (assemble n a b u v) := by
  have t := assembled_tri n a b l.tri r.tri
  apply (profile_iff t b).mpr
  rw [assembled_root,assembled_left]
  refine ⟨z,l,r.copy ((branch_tri t b).comp (branch_tri t (!b))) ?_⟩
  exact fun x i hi => (assembled_right n a b l.tri r.tri x i hi).symm

theorem Same.refl (n : Nat) (f : Transform) : Same n f f := fun _ _ _ => rfl

theorem Same.symm (h : Same n f g) : Same n g f := fun _ _ hi => (h _ _ hi).symm

theorem Same.trans (h : Same n f g) (p : Same n g u) : Same n f u :=
  fun _ _ hi => (h _ _ hi).trans (p _ _ hi)

theorem Same.branch (h : Same (n+1) f g) (b : Bool) :
    Same n (Lift.branch b f) (Lift.branch b g) :=
  fun x i hi => h (push b x) (i+1) (by omega)

theorem Same.comp (h : Same n f g) (p : Same n u v) (a : Unitriangular v) :
    Same n (u ∘ f) (v ∘ g) :=
  fun x i hi => (p _ _ hi).trans (a.preserve (h x) i hi)

theorem Same.factors (h : Same (n+1) f g) (t : Unitriangular g) (b c : Bool) :
    Same n (Lift.factors b f c) (Lift.factors b g c) := by
  cases c
  · exact h.branch b
  exact (h.branch b).comp (h.branch _) (branch_tri t _)

theorem table_iff (t : Unitriangular f) (r : Unitriangular g) (b : Bool) :
    Same (n+1) f g ↔ chi f 0 = chi g 0 ∧ Same n (factors b f false) (factors b g false) ∧
      Same n (factors b f true) (factors b g true) := by
  constructor
  · exact fun h => ⟨h.chi (by omega),h.factors r b false,h.factors r b true⟩
  rintro ⟨z,left,right⟩ x
  have e : Same n (branch b f) (branch b g) := left
  have d : Same n (branch (!b) f) (branch (!b) g) := by
    have p : Same n (branch (!b) f ∘ branch b f) (branch (!b) g ∘ branch b f) :=
      right.trans (e.symm.comp (Same.refl _ _) (branch_tri r _))
    intro y i hi
    have q := undoAt_right (branch_tri t b) n y
    exact ((branch_tri t (!b)).preserve q i hi).symm.trans
      ((p _ _ hi).trans ((branch_tri r (!b)).preserve q i hi))
  rw [← push_rest x,root_move t,root_move r,z]
  apply push_agree
  by_cases p : x 0 = b
  · rw [p];exact e _
  rw [show x 0 = !b from (show ∀ a b : Bool, a ≠ b → a = !b by decide) _ _ p]
  exact d _

theorem assembled_table (t : Unitriangular u) (r : Unitriangular v) (p : Unitriangular f) :
    Same (n+1) (assemble n a b u v) f ↔ a = chi f 0 ∧
      Same n u (factors b f false) ∧ Same n v (factors b f true) := by
  rw [table_iff (assembled_tri n a b t r) p b,assembled_root,assembled_left]
  have e := assembled_right n a b t r
  exact and_congr_right (fun _ => and_congr_right (fun _ =>
    ⟨fun h => e.symm.trans h,fun h => e.trans h⟩))

end Rule30.Controlled.Exact.Lift
