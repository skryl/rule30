import Rule30.ForwardLoomOrchard

/-! Sweep counts and command counts agree on actual exhaustion.
After extinction an idle sweep can advance the counted clock
by one command because the empty state is absorbing. -/
namespace Rule30.ForwardLoom.Orchard
open Beacon (program)
open Beacon.Source (State cfg atStep add stopped)

def rounds (s : State) := iterateSource sweep s

theorem pause (s : State) (m n : Nat) :
    rounds s (m+n)=rounds (rounds s m) n := by
  induction m generalizing s with
  | zero => rw [Nat.zero_add];rfl
  | succ m ih =>
    rw [Nat.succ_add]
    exact ih (sweep s)

theorem advance (s : State) (m : Nat) :
    rounds s (m+1)=sweep (rounds s m) := pause s m 1

theorem ticks (s : State) (m : Nat) : ∃ t,m≤t ∧ rounds s m=atStep s t := by
  induction m with
  | zero => exact ⟨0,Nat.le_refl _,rfl⟩
  | succ m ih =>
    obtain ⟨t,l,q⟩ := ih
    rw [advance,q]
    cases u : atStep s t with
    | mk p w =>
      cases w with
      | nil =>
        refine ⟨t+1,by omega,?_⟩
        rw [add,u];rfl
      | cons b w =>
        refine ⟨t+(b::w).length,by rw [List.length_cons];omega,?_⟩
        rw [add,u];rfl

theorem persists {s : State} (h : CTS.halted (rounds s 0)) (m : Nat) :
    CTS.halted (rounds s m) := by
  obtain ⟨t,_,q⟩ := ticks s m
  rw [q]
  exact stopped (show CTS.halted s from h) t

theorem previous {s : State} {i j : Nat} (h : ¬CTS.halted (rounds s j)) (l : i≤j) :
    ¬CTS.halted (rounds s i) := by
  intro u
  rw [show j=i+(j-i) by omega,pause] at h
  exact h (persists u _)

theorem exhausted (s : State) :
    Halts CTS.next CTS.halted s ↔ ∃m,CTS.halted (rounds s m) := by
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨t,l,q⟩ := ticks s i
    refine ⟨i,?_⟩
    rw [q,show t=i+(t-i) by omega,add]
    exact stopped h _
  rintro ⟨m,h⟩
  obtain ⟨t,_,q⟩ := ticks s m
  rw [q] at h
  exact ⟨t,h⟩

end Rule30.ForwardLoom.Orchard
