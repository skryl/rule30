import Rule30.BobbinLogicPendulumBurst

/-! The maximal power of five required for synchronization is
determined by one trajectory. The next offset is linear on its
whole current class. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pendulum
open Action (rep act)
open Branch (jump sec rank)
set_option Elab.async false

/-- This trajectory computes the shared displacement. It is a
description of the runs. Neither its words nor its digits are
supplied to the physical source after installation. -/
def guide : Nat → Tape
  | 0 => block
  | t+1 => let w := guide t
           sec (if jump w=0 then w else rep w 5) 2

def offset (t : Nat) := jump (guide t)

def depth : Nat → Nat
  | 0 => 0
  | t+1 => if offset t=0 then depth t else depth t+1

def modulus (t : Nat) := 5^depth t

theorem modulus.succ (t : Nat) :
    modulus (t+1)=if offset t=0 then modulus t else modulus t*5 := by
  unfold modulus
  rw [depth];split
  · rfl
  rw [Nat.pow_succ]

theorem Guide (t : Nat) :
    Steady 2 (rep block (modulus t)) t ∧
    iterate 2 (rep block (modulus t)) t=guide t := by
  induction t with
  | zero => exact ⟨fun _ a => False.elim (by omega),rfl⟩
  | succ t ih =>
    obtain ⟨s,e⟩ := ih
    have f : delta 2 (rep block (modulus t)) t=offset t := congrArg jump e
    rw [modulus.succ,guide]
    change _ ∧ _ = sec (if offset t=0 then guide t else rep (guide t) 5) 2
    split
    · next h => exact ⟨s.next (f.trans h),by rw [iterate,e]⟩
    rw [Action.rep.mul]
    exact ⟨s.five,by rw [iterate,s.copies,e]⟩

theorem multiple (t m : Nat) :
    Steady 2 (rep block (modulus t*m)) t ∧
    delta 2 (rep block (modulus t*m)) t=phase m*offset t := by
  obtain ⟨s,e⟩ := Guide t
  rw [Action.rep.mul]
  exact ⟨s.multiple _,by rw [s.scale,delta,e];rfl⟩

theorem only (t m : Nat) (h : Steady 2 (rep block m) t) : modulus t∣m := by
  induction t with
  | zero => exact Nat.one_dvd _
  | succ t ih =>
    obtain ⟨u,rfl⟩ := ih (h.earlier (Nat.le_succ _))
    rw [modulus.succ]
    split
    · exact Nat.dvd_mul_right _ _
    next a =>
      have b := h t (Nat.lt_succ_self _)
      rw [(multiple t u).2] at b
      have d := (show ∀i j : Digit,j≠0 → i*j=0 → i=0 by decide) _ _ a b
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero (congrArg Fin.val d))

theorem periodic (t n : Nat) : Sync n t ↔ modulus t∣n+1 := by
  rw [sync]
  exact ⟨only _ _,fun ⟨m,e⟩ => e.symm ▸ (multiple _ m).1⟩

theorem signal (t n m : Nat) (e : n+1=modulus t*m) :
    Sync n t ∧ rear n (t+1)=beat (t+1)+phase m*offset t := by
  have p := (periodic t n).mpr ⟨m,e⟩
  exact ⟨p,by rw [p.next,e,(multiple t m).2]⟩

theorem pulse (t n m : Nat) (e : n+1=modulus t*m) (a : ¬5∣m) (b : offset t≠0) :
    Alarm n t (phase m*offset t) := by
  obtain ⟨u,v⟩ := signal t n m e
  exact ⟨u,v,(show ∀i j : Digit,i≠0 → j≠0 → i*j≠0 by decide) _ _ (nonzero m a) b⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Pendulum
