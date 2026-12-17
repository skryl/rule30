import Rule30.BobbinLogicPendulumOrder

/-! The two possible outcomes for this single fixed template.
Either all levels have their own first deviation or there is an
exact power-of-five test for a permanent nonconstant oscillator. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pendulum
set_option Elab.async false

def Open := ∀k,∃t,Event k t
def Limit (K : Nat) := (∃u,depth u=K) ∧ ∀t,depth t≤K

variable {n t k K : Nat}

theorem reached (a : k<depth t) : ∃u,Event k u := by
  induction t with
  | zero => exact False.elim (Nat.not_lt_zero _ a)
  | succ t ih =>
    by_cases b : k<depth t
    · exact ih b
    rw [depth] at a
    split at a
    · contradiction
    next e => exact ⟨t,by omega,e⟩

theorem top (b : ∀t,depth t≤k) : ∃K,Limit K := by
  induction k with
  | zero => exact ⟨0,⟨0,rfl⟩,b⟩
  | succ k ih =>
    by_cases a : ∃t,depth t=k+1
    · exact ⟨_,a,b⟩
    apply ih
    intro t
    have c := b t
    have d : depth t≠k+1 := fun e => a ⟨t,e⟩
    omega

theorem dichotomy : Open ∨ ∃K,Limit K := by
  by_cases h : ∃K,Limit K
  · exact Or.inr h
  left;intro k
  apply Classical.byContradiction
  intro r
  exact h (top (k:=k) (fun t => Nat.le_of_not_gt (fun l => r (reached l))))

theorem Limit.events (h : Limit K) : (∃t,Event k t) ↔ k<K := by
  constructor
  · rintro ⟨t,g⟩
    have b := h.2 (t+1)
    rw [g.after] at b
    exact b
  intro l
  obtain ⟨t,e⟩ := h.1
  exact reached (t:=t) (by rwa [e])

theorem Limit.sync (h : Limit K) (n : Nat) : Forever n ↔ 5^K∣n+1 := by
  constructor
  · intro f
    obtain ⟨t,e⟩ := h.1
    have a := (periodic _ _).mp (f t)
    rwa [modulus,e] at a
  intro a t
  exact (periodic _ _).mpr (Nat.dvd_trans (Nat.pow_dvd_pow _ (h.2 t)) a)

theorem Limit.active (h : Limit K) (a : 5^K∣n+1) (t : Nat) :
    rear n t=beat t ∧ minimum t≤Energy.threes (turns (start n) t).ones := by
  have v := (h.sync n).mpr a
  exact ⟨v _ _ (Nat.le_refl t),(v _).burst⟩

theorem Open.ends (h : Open) (n : Nat) : ¬Forever n := by
  intro b
  obtain ⟨t,l,_⟩ := h (n+1)
  have a := (periodic _ _).mp (b t)
  rw [modulus,l] at a
  have c := Nat.le_of_dvd (Nat.succ_pos _) a
  have f : n+1<5^(n+1) := Nat.lt_pow_self (by decide : 1<5)
  omega

theorem Open.alarm (h : Open) (k : Nat) :
    ∃t,Event k t ∧ ∀n m,n+1=5^k*m → ¬5∣m → Alarm n t (phase m*offset t) := by
  obtain ⟨t,e⟩ := h k
  exact ⟨t,e,fun _ m => e.unit m⟩

theorem disjoint (h : Open) (g : Limit K) : False :=
  (Nat.lt_irrefl K) ((g.events (k:=K)).mp (h K))

end Rule30.ForwardLoom.Bobbin.Fifo.Pendulum
