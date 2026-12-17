import Rule30.BobbinLogicMemoryLevels

/-! Actual decision dates for the first repeated drivers, with
no separate timing prefix. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Memory
open Pendulum (delta Steady Slip)
open Action (act)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

theorem event (k t : Nat) (d : Digit)
    (a : act (driver (5^k)) (List.replicate t 0)=List.replicate t 0)
    (e : delta 0 (driver (5^k)) t=d) (g : d≠0) : Decision k t :=
  ⟨d,Pendulum.stable _ _ _ a,e,g⟩

theorem early : Decision 0 0 ∧ Decision 1 1 ∧ Decision 2 6 ∧ Decision 3 7 := by
  refine ⟨event _ _ 1 ?_ ?_ (by decide),event _ _ 2 ?_ ?_ (by decide),
    event _ _ 3 ?_ ?_ (by decide),event _ _ 3 ?_ ?_ (by decide)⟩ <;>
    decide +kernel

theorem threshold {K : Nat} (h : Stable K) : 4≤K :=
  Nat.le_of_not_gt (fun l => early.2.2.2.excludes (by omega) h)

theorem stronger :
    (∀k,Level k) ∨ ∃K,4≤K ∧ (∀k,k<K → Level k) ∧ (∀n,5^K∣n+1 → Keeps n) := by
  rcases outcome with h|⟨K,g,e⟩
  · exact Or.inl h
  have c : 0<5^K := Nat.pow_pos (by decide)
  have a := e (5^K-1) (by rw [Nat.sub_add_cancel c];exact Nat.dvd_refl _)
  unfold Keeps at a
  rw [Nat.sub_add_cancel c] at a
  exact Or.inr ⟨K,threshold (K:=K) a,g,e⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Memory
