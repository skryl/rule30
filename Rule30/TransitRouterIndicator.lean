import Rule30.TransitRouterRead

/-!
There are two finite tests. One detects every gate, including a
suppressed output. The other detects only gates enabling the next
scan. Both are exact on every tick, without an elapsed time input.
-/
namespace Rule30.Transit.Router.Base
open Ruler Panel

variable (s : Base) (x : Row)

def emit := s.Window (frame x 1) (s.test x) 0
def turn := s.emit x ∨ s.Window (frame x 1) (s.test x) s.p

instance : Decidable (s.emit x) := by unfold emit;infer_instance
instance : Decidable (s.turn x) := by unfold turn;infer_instance

namespace Live
variable {s x} {b : Bool} {t : Nat}

theorem enabled (h : s.Live b x t) (a : Blank s.e.seed) :
    s.emit x ↔ 2*s.p ∣ t+1 := by
  rw [emit,h.tested a,Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro u
    have z := ((h.time 1).same (u.live a ((h.blank a).time _))).2
    simpa only [Nat.zero_mod] using z
  intro u
  have z := (h.time 1).residue.window
  rwa [u] at z

theorem step (h : s.Live b x t) (a : Blank s.e.seed) :
    s.turn x ↔ s.p ∣ t+1 := by
  rw [turn,h.enabled a,h.tested a]
  have p := s.positive
  constructor
  · rintro (u|u)
    · exact Nat.dvd_trans (Nat.dvd_mul_left _ _) u
    have v := ((h.time 1).same (u.live a ((h.blank a).time _))).2
    have k : s.p ∣ 2*s.p := Nat.dvd_mul_left _ _
    rw [Nat.dvd_iff_mod_eq_zero,← Nat.mod_mod_of_dvd _ k,v,
      Nat.mod_mod_of_dvd _ k,Nat.mod_self]
  intro v
  have k : s.p ∣ 2*s.p := Nat.dvd_mul_left _ _
  have w := Nat.mod_lt (t+1) (show 0<2*s.p by omega)
  have z : s.p ∣ (t+1)%(2*s.p) := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ k]
    exact Nat.mod_eq_zero_of_dvd v
  obtain ⟨m,u⟩ := z
  by_cases j : m=0
  · rw [j,Nat.mul_zero] at u
    exact Or.inl (Nat.dvd_of_mod_eq_zero u)
  have l : m=1 := by
    by_cases e : 2≤m
    · have c := Nat.mul_le_mul_left s.p e
      omega
    omega
  rw [l,Nat.mul_one] at u
  have r := (h.time 1).residue.window
  rw [u] at r
  exact Or.inr r

theorem visible (h : s.Live b x t) (a : Blank s.e.seed) (u : s.turn x) :
    s.Cell b x ∧ (s.emit x ↔ (x s.j ^^ b)=true) := by
  obtain ⟨n,v⟩ := (h.step a).mp u
  have k := h.before v
  refine ⟨h.cell ⟨n,v⟩,?_⟩
  have e : 2*s.p ∣ s.p*n ↔ 2 ∣ n := by
    rw [Nat.mul_comm 2]
    exact ⟨Nat.dvd_of_mul_dvd_mul_left s.positive,Nat.mul_dvd_mul_left _⟩
  rw [h.enabled a,v,e,k.2.1,Nat.dvd_iff_mod_eq_zero]
  have d : ((!b ^^ Junction.odd n) ^^ b)= !Junction.odd n :=
    (show ∀ a b : Bool, ((!a ^^ b) ^^ a)= !b by decide) _ _
  rw [d,Junction.odd]
  by_cases f : n%2=0
  · simp [f]
  simp [show n%2=1 by omega]

end Live
end Rule30.Transit.Router.Base
