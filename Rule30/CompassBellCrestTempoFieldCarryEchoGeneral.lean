import Rule30.CompassBellCrestTempoFieldCarryEchoEncoding

/-! Three windows suffice for the first marked reply of an arbitrary padded operand
stream. This version requires neither the three-letter code nor bounded runs of ones. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Echo
open Pulse (Word)
open Recur
open Choral


open Lilt (pulse hears)

def onset (r : Nat → Row) (t : Nat) :=
  edge r 1 (t-period) ∧ ¬hears r (t-period) ∧ ¬hears r t

variable {m : Menu} {k t : Nat} {r : Nat → Row}

theorem starts (h : Pattern r (emits m false)) (t : Nat) :
    onset r t ↔ ∃k,t=pulse k ∧ joint m k ∧ ¬joint m (k-1) ∧ 2≤k := by
  constructor
  · rintro ⟨g,q⟩
    obtain ⟨j,l,p,a⟩ := (inputs h _).mp g
    have e : t=pulse (j+1) := by unfold pulse period at p;unfold pulse period;omega
    rw [e] at q
    refine ⟨_,e,(previous h (by omega)).mp q,?_,by omega⟩
    rw [Nat.add_sub_cancel,joint,a,Bool.and_false]
    decide
  rintro ⟨k,rfl,q,v,g⟩
  refine ⟨?_,(previous h (by omega)).mpr q⟩
  rw [show pulse k-period=pulse (k-1) by unfold pulse period;omega,fresh h (by omega)]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤k by omega)
  rw [show 1+j=j+1 by omega,joint,Bool.and_eq_true,Recur.state] at q
  rw [show 1+j=j+1 by omega,Nat.add_sub_cancel] at v ⊢
  rw [joint] at v
  cases p : Recur.state m false j <;> cases u : m j <;> simp [p,u,Recur.result] at q v ⊢

theorem firstPossible (p : m 0=true) (g : joint m k) : 2≤k := by
  cases k
  · exact False.elim (Bool.false_ne_true ((Bool.and_eq_true _ _).mp g).1)
  rename_i k
  cases k
  · rw [joint,Recur.state,Recur.state] at g
    rw [p] at g
    exact False.elim (Bool.false_ne_true ((Bool.and_eq_true _ _).mp g).1)
  omega

theorem hasOnset (s : m 0=true) (h : Pattern r (emits m false)) (q : joint m k) :
    ∃t,t≤pulse k ∧ onset r t := by
  induction k with
  | zero => have := firstPossible s q;omega
  | succ k ih =>
    by_cases p : joint m k
    · obtain ⟨t,l,u⟩ := ih p
      exact ⟨t,by unfold pulse period at *;omega,u⟩
    exact ⟨_,Nat.le_refl _,(starts h _).mpr ⟨_,rfl,q,by rwa [Nat.add_sub_cancel],firstPossible s q⟩⟩

theorem anyMenu (s : m 0=true) (h : Pattern r (emits m false)) :
    (∃t,onset r t) ↔ ∃k,joint m k := by
  constructor
  · rintro ⟨t,q⟩
    obtain ⟨k,_,g,_⟩ := (starts h t).mp q
    exact ⟨k,g⟩
  rintro ⟨k,q⟩
  obtain ⟨t,_,g⟩ := hasOnset s h q
  exact ⟨t,g⟩

theorem tail (w : Word) (k : Nat) : Chime.menu (true::w) (k+1)=Chime.menu w k := by
  simp [Chime.menu]

theorem shift (w : Word) (k : Nat) :
    Recur.state (Chime.menu (true::w)) false (k+1)=Recur.state (Chime.menu w) false k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Recur.state,ih,tail,Recur.state]

theorem padded (w : Word) :
    (∃k,joint (Chime.menu (true::w)) k) ↔ ∃k,joint (Chime.menu w) k := by
  constructor
  · rintro ⟨k,h⟩
    cases k with
    | zero => exact False.elim (Bool.false_ne_true ((Bool.and_eq_true _ _).mp h).1)
    | succ k =>
      rw [joint,shift,tail] at h
      exact ⟨k,h⟩
  rintro ⟨k,h⟩
  refine ⟨k+1,?_⟩
  rw [joint,shift,tail]
  exact h

theorem general (w : Word) :
    (∃t,onset (run (Choral.seed (true::w))) t) ↔ Halts CTS.next Chime.target.marked (Chime.start w) := by
  rw [Choral.seed,anyMenu (m:=Chime.menu (true::w)) rfl (installed _ false),padded,←Chime.detects]
  constructor
  · rintro ⟨k,h⟩
    refine ⟨Chime.finish k,(Chime.completes _ _).mpr ⟨k,rfl,?_⟩⟩
    rw [Chime.sample,Chime.atOne]
    exact h
  rintro ⟨t,q⟩
  obtain ⟨k,_,h⟩ := (Chime.completes _ _).mp q
  rw [Chime.sample,Chime.atOne] at h
  exact ⟨k,h⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Echo
