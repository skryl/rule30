import Rule30.CompassBellCrestTempoFieldCarryEchoTriple

/-! A fixed predicate on four eleven-tick windows recognizes every marked
reply. Neither the turn index nor a launch schedule occurs in it. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Echo
open Pulse (Word)
open Recur
open Choral


open Lilt (hears pulse)

def report (r : Nat → Row) (t : Nat) :=
  (edge r 1 (t-period) ∨ edge r 1 (t-2*period)) ∧
    ¬hears r (t-period) ∧ ¬hears r t

def joint (m : Menu) (k : Nat) := (Recur.state m false k && m k)=true

variable {m : Menu} {r : Nat → Row} {t k : Nat}

theorem previous (h : Pattern r (emits m false)) (l : 1≤k) :
    (¬hears r (pulse k-period) ∧ ¬hears r (pulse k)) ↔ joint m k := by
  rw [show pulse k-period=pulse (k-1) by unfold pulse period;omega,h.data,h.data,
    emits,emits,Nat.sub_add_cancel l,Recur.state,joint]
  cases Recur.state m false k <;> cases m k <;> decide

theorem predecessor (h : Coded m) (g : joint m k) :
    3≤k ∧ ((1≤k-1 ∧ m (k-1)=false) ∨ (1≤k-2 ∧ m (k-2)=false)) := by
  rw [joint,Bool.and_eq_true] at g
  have a : k≠0 := by rintro rfl;exact Bool.false_ne_true g.1
  have b : k≠1 := by
    rintro rfl
    exact Bool.false_ne_true ((h.2 0).2.symm.trans g.2)
  have c : k≠2 := by rintro rfl;exact Bool.false_ne_true (h.1.symm.trans g.2)
  refine ⟨by omega,?_⟩
  let j := k/3
  rcases show k=3*j ∨ k=3*j+1 ∨ k=3*j+2 by unfold j;omega with p|p|p
  · exact Or.inr ⟨by omega,by rw [show k-2=3*(j-1)+1 by omega];exact (h.2 _).2⟩
  · exact False.elim (Bool.false_ne_true ((h.2 j).2.symm.trans (p ▸ g.2)))
  exact Or.inl ⟨by omega,by rw [show k-1=3*j+1 by omega];exact (h.2 _).2⟩

theorem exact (h : Pattern r (emits m false)) (u : Coded m) (t : Nat) :
    report r t ↔ ∃k,t=pulse k ∧ joint m k := by
  constructor
  · rintro ⟨a,g⟩
    rcases a with p|p
    · obtain ⟨i,l,d⟩ := h.slots p
      have s : t=pulse (i+1) := by unfold pulse period at *;omega
      rw [s] at g
      exact ⟨_,s,(previous h (by omega)).mp g⟩
    obtain ⟨i,l,d⟩ := h.slots p
    have s : t=pulse (i+2) := by unfold pulse period at *;omega
    rw [s] at g
    exact ⟨_,s,(previous h (by omega)).mp g⟩
  rintro ⟨k,rfl,g⟩
  obtain ⟨l,p⟩ := predecessor u g
  refine ⟨?_,(previous h (by omega)).mpr g⟩
  rcases p with p|p
  · left
    rw [show pulse k-period=pulse (k-1) by unfold pulse period;omega]
    exact (fresh h p.1).mpr p.2
  right
  rw [show pulse k-2*period=pulse (k-2) by unfold pulse period;omega]
  exact (fresh h p.1).mpr p.2

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Echo
