import Rule30.QuickLibrarySteerPicketRimSound

namespace Rule30.Quick.Seven.Library.Steer.Picket.Rim
open Vault Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! The first mismatch may move either way. Its position plus
its phase-dependent rank never increases. -/

open Scan

def Front (x : Row) (t : Nat) (i : Int) :=
  (∀j<i,x j=bg t j) ∧ x i≠bg t i

def edge (x : Row) (t : Nat) (i : Int) : Int :=
  i+rank (profile t i) x (i+1)

variable {x : Row} {t : Nat} {i : Int}

theorem Front.next (h : Front x t i) :
    ∃j,Front (Rule30.step x) (t+1) j ∧ edge (Rule30.step x) (t+1) j≤edge x t i := by
  have e : x i= !bg t i := by
    have p := h.2
    cases a : x i <;> cases b : bg t i <;> simp [a,b] at p ⊢
  have u := complete t i
  simp only [test] at u
  rw [←h.1 (i-1) (by omega),←h.1 (i-2) (by omega),←e] at u
  have q : Rule30.step x (i-1)=localRule (x (i-2)) (x (i-1)) (x i) := by
    rw [Rule30.step,show i-1-1=i-2 by omega,show i-1+1=i by omega]
  rw [←q] at u
  have s := verified x i (advance_proper (s:=seek 0) True.intro _ _ _) u
  have z : Safe (t+1) (Rule30.step x) (i-1)
      (rank (profile t i) x (i+1)+1) (seek 0) := by
    apply revertStep
    rw [show i-1+1=i by omega]
    exact s
  obtain ⟨j,l,g,b,d⟩ := z
  refine ⟨j,⟨?_,b⟩,?_⟩
  · intro r w
    by_cases a : i-1≤r
    · exact g r a w
    rw [background,run,Rule30.step,Rule30.step,h.1 (r-1) (by omega),h.1 r (by omega),
      h.1 (r+1) (by omega),background,background,background]
  unfold edge
  omega

theorem Front.at (h : Front x 0 i) (t : Nat) :
    ∃j, Front (run x t) t j ∧ edge (run x t) t j ≤ edge x 0 i := by
  induction t with
  | zero => exact ⟨i,h,Int.le_refl _⟩
  | succ t ih =>
    obtain ⟨d,g,b⟩ := ih
    obtain ⟨j,q,l⟩ := g.next
    exact ⟨j,q,Int.le_trans l b⟩

theorem Front.margin (h : Front x 0 i) (t : Nat) :
    ∃j≤i+cap (profile 0 i),run x t j≠run stock t j := by
  obtain ⟨j,g,l⟩ := h.at t
  have v := upper (fitted 0 i).1 x (i+1)
  unfold edge at l
  refine ⟨j,by omega,?_⟩
  rw [←background]
  exact g.2

theorem Front.distance (h : Front x 0 i) (t : Nat) :
    ∃j≤i+207,run x t j≠run stock t j := by
  obtain ⟨j,l,e⟩ := h.margin t
  have a := (fitted 0 i).2
  exact ⟨j,by omega,e⟩

theorem Front.pin (h : Front x 0 i) (r : i%7=2) (t : Nat) :
    ∃j≤i+5,run x t j≠run stock t j := by
  obtain ⟨j,l,e⟩ := h.margin t
  rw [pulse _ r] at l
  exact ⟨j,l,e⟩

theorem Front.missing (h : Front x 0 i) (k n : Nat) (p : i+cap (profile 0 i)<span k) :
    ¬ Prefix (run x (4*n)) (span k) := by
  obtain ⟨j,l,e⟩ := h.margin (4*n)
  have u : run stock (4*n)=stock := by
    clear e
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.mul_succ,run_add,ih,cycle]
  intro g
  rw [u] at e
  exact e (g _ (by omega))

end Rule30.Quick.Seven.Library.Steer.Picket.Rim
