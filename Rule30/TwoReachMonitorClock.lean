import Rule30.TwoReachMonitor

/-!
A controller can have arbitrarily large configurations between thin
interfaces. Only a cofinal set of common checkpoints must admit d
distinct keys. Transitions, tests and the common input stream may all
depend on absolute time. No periodicity or injectivity is required.
-/
namespace Rule30.Two.Reach.Monitor
variable {α σ β : Type} {d : Nat}

structure Orbit (α σ : Type) where
  cutoff : α → Nat
  state : α → Nat → σ
  signal : α → Nat → Bool
  follows : ∀ x y t, cutoff x≤t → cutoff y≤t → state x t=state y t →
    signal x t=signal y t ∧ state x (t+1)=state y (t+1)

namespace Orbit
variable (o : Orbit α σ)

/-- One explicit sufficient condition for an orbit. After each
input's own readiness date it receives the common future commands. -/
def protocol (cutoff : α → Nat) (commands : α → Nat → β) (state : α → Nat → σ)
    (move : Nat → β → σ → σ) (test : Nat → β → σ → Bool)
    (update : ∀ x t, state x (t+1)=move t (commands x t) (state x t))
    (tail : ∀ x y t, cutoff x≤t → cutoff y≤t → commands x t=commands y t) :
    Orbit α σ where
  cutoff := cutoff
  state := state
  signal := fun x t => test t (commands x t) (state x t)
  follows x y t l h e := by rw [update,update,tail x y t l h,e];exact ⟨rfl,rfl⟩

theorem synchronized {x y : α} {t : Nat} (l : o.cutoff x≤t)
    (h : o.cutoff y≤t) (e : o.state x t=o.state y t) (j : Nat) (g : t≤j) :
    o.state x j=o.state y j ∧ o.signal x j=o.signal y j := by
  have q : o.state x j=o.state y j := by
    induction j with
    | zero => rw [show t=0 by omega] at e;exact e
    | succ j ih =>
      by_cases z : t=j+1
      · rw [z] at e;exact e
      exact (o.follows _ _ _ (by omega) (by omega) (ih (by omega))).2
  exact ⟨q,(o.follows _ _ _ (by omega) (by omega) q).1⟩

/-- The key may be unavailable at most times. Its presence is tested
locally, without computing a bound on the next common checkpoint. -/
structure Interface (d : Nat) where
  key : α → Nat → Option (Fin d)
  determines : ∀ x y t a, o.cutoff x≤t → o.cutoff y≤t →
    key x t=some a → key y t=some a → o.state x t=o.state y t
  recurrent : ∀ n, ∃ t, n≤t ∧ ∀ x, o.cutoff x≤t → (key x t).isSome=true

private theorem max_date (l : List α) : ∃ n, ∀ x∈l, o.cutoff x≤n := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨o.cutoff a+n,?_⟩
    intro x f
    rcases List.mem_cons.mp f with rfl|v
    · omega
    have := h x v
    omega

def monitor (i : o.Interface d) : Device α d where
  signal := o.signal
  key := fun x t => if o.cutoff x≤t then i.key x t else none
  same x y t a r s := by
    split at r
    · rename_i l
      split at s
      · rename_i h
        rintro ⟨j,g,v⟩
        exact ⟨j,g,(o.synchronized l h (i.determines _ _ _ _ l h r s) j g).2.symm.trans v⟩
      contradiction
    contradiction
  common u _ := by
    obtain ⟨n,h⟩ := o.max_date u
    obtain ⟨t,z,g⟩ := i.recurrent n
    refine ⟨t,?_⟩
    intro x l
    have e := Nat.le_trans (h x l) z
    rw [if_pos e]
    exact g x e

theorem decision (i : o.Interface d) :
    ∃ (u : List α) (a : (o.monitor i).Advice u), u.length≤d ∧
      ∀ x, Device.answer a x=true ↔ Hit o.signal x :=
  (o.monitor i).decision

def full (c : Orbit α (Fin d)) : c.Interface d where
  key x t := some (c.state x t)
  determines _ _ _ _ _ _ e g := Option.some.inj (e.trans g.symm)
  recurrent n := ⟨n,Nat.le_refl _,fun _ _ => rfl⟩

theorem finite (c : Orbit α (Fin d)) :
    ∃ (u : List α) (a : (c.monitor (full c)).Advice u), u.length≤d ∧
      ∀ x, Device.answer a x=true ↔ Hit c.signal x :=
  c.decision (full c)

end Orbit
end Rule30.Two.Reach.Monitor
