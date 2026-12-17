import Rule30.BobbinLogicMemoryPermanent

/-! Release times are determined by the length of the repeated
driver. No delay word is supplied on this route. The stored program
can depend on the chosen driver and both desired continuations. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Memory
open Action (rep act)
open Pendulum (delta Steady Locked)
open Branch (rank)
set_option Elab.async false

variable {j k t : Nat}

theorem Decision.late (h : Decision k t) : k<rank (t+1) := by
  obtain ⟨d,_,a,z⟩ := h
  apply Nat.lt_of_not_ge
  intro l
  obtain ⟨m,e⟩ := Nat.pow_dvd_pow 5 l
  have h := Branch.cancel marker (List.replicate (t+1) 0)
  rw [List.length_replicate] at h
  have g : Steady 0 (driver (5^k)) (t+1) := by
    rw [driver,e,Action.rep.mul]
    exact (Pendulum.stable _ _ _ h).multiple _
  exact z (a.symm.trans (g _ (Nat.lt_succ_self _)))

theorem Decision.excludes (h : Decision k t) (l : j≤k) : ¬Stable j := by
  obtain ⟨d,_,a,z⟩ := h
  intro b
  obtain ⟨m,e⟩ := Nat.pow_dvd_pow 5 l
  have r : Locked 0 (driver (5^k)) := by
    rw [driver,e,Action.rep.mul]
    exact fun u => (b u).multiple _
  exact z (a.symm.trans (r _ _ (Nat.lt_succ_self _)))

theorem fork (k : Nat) : Stable k ∨ ∃t,Decision k t :=
  Pendulum.alternatives 0 (driver (5^k))

theorem minimal (h : Stable j) :
    ∃K,Stable K ∧ ∀k,k<K → ∃t,Decision k t := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases b : ∃k,k<j ∧ Stable k
    · obtain ⟨k,l,g⟩ := b
      exact ih k l g
    refine ⟨j,h,?_⟩
    intro k l
    exact (fork k).resolve_left (fun a => b ⟨k,l,a⟩)

def Level (k : Nat) :=
  ∃t,Decision k t ∧ k<rank (t+1) ∧
    ∃m,1≤m ∧ m≤4 ∧ ∃a,∀n,a≤n → Switch (driver (5^k*m-1)) t n

theorem Decision.level (h : Decision k t) : Level k := ⟨t,h,h.late,h.program⟩

theorem outcome :
    (∀k,Level k) ∨ ∃K,(∀k,k<K → Level k) ∧ (∀n,5^K∣n+1 → Keeps n) := by
  by_cases b : ∃j,Stable j
  · right
    obtain ⟨j,h⟩ := b
    obtain ⟨K,g,f⟩ := minimal h
    refine ⟨K,?_,fun _ => stableCopies g⟩
    intro k l
    obtain ⟨t,e⟩ := f k l
    exact e.level
  left
  intro k
  obtain ⟨t,h⟩ := (fork k).resolve_left (fun h => b ⟨k,h⟩)
  exact h.level

theorem alternatives (T : Nat) :
    (∃n t,T≤t ∧ ∃a,∀k,a≤k → Switch (driver n) t k) ∨ ∃n,Keeps n := by
  rcases outcome with h|⟨K,_,e⟩
  · obtain ⟨t,_,l,m,_,_,v⟩ := h T
    left
    refine ⟨5^T*m-1,t,?_,v⟩
    unfold rank at l;omega
  right
  have c : 0<5^K := Nat.pow_pos (by decide)
  exact ⟨5^K-1,e _ (by rw [Nat.sub_add_cancel c];exact Nat.dvd_refl _)⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Memory
