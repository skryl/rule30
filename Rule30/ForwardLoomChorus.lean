import Rule30.ForwardLoomEchoBeat

/-! Observe just the conjunction of sites 0 and 2. Five consecutive
observations suffice to detect a departure from the waiting orbit.
The two individual histories and the initial phase are unnecessary. -/
namespace Rule30.ForwardLoom.Chorus
open Rotor.Front.Pair.Compass.Queue.Flare

abbrev Phase := Fin 11

def advance (p : Phase) (j : Nat) : Phase := ⟨(p.val+j)%11,by omega⟩
def pulse (p : Phase) := (0x1d6 : Nat).testBit p.val
def sample (x : Row) (t : Nat) : Bool := run x t 0 && run x t 2

def fits (x : Row) (t : Nat) (p : Phase) :=
  ∀j : Fin 5, sample x (t+j.val)=pulse (advance p j.val)

/-- Fire at the most recent tick of the five-sample window. -/
def alarm (x : Row) (t : Nat) : Prop :=
  4≤t ∧ ¬∃p, fits x (t-4) p

def listening (x : Row) (s : Nat) := ∃ t, s+4≤t ∧ alarm x t
def earliestReport (x : Row) (t : Nat) :=
  alarm x t ∧ ∀u<t, ¬alarm x u

variable {t s u : Nat} {x : Row} {p q : Phase}

theorem advance_zero (p : Phase) : advance p 0=p := by
  apply Fin.ext
  dsimp [advance]
  omega

theorem advance_add (p : Phase) (t u : Nat) :
    advance (advance p t) u=advance p (t+u) := by
  apply Fin.ext
  dsimp [advance]
  omega

theorem unique : ∀ p q : Phase,
    (∀ j : Fin 4, pulse (advance p j.val)=pulse (advance q j.val)) → p=q := by
  decide +kernel

theorem overlap (a : fits x t p) (b : fits x (t+1) q) : advance p 1=q := by
  apply unique
  intro j
  rw [advance_add,←b ⟨j.val,by omega⟩]
  simpa only [Nat.add_assoc] using (a ⟨1+j.val,by omega⟩).symm

theorem quiet (a : ¬ listening x s) :
    ∃ p, ∀ j, sample x (s+j)=pulse (advance p j) := by
  have e (j : Nat) : ∃p, fits x (s+j) p := by
    apply Classical.byContradiction
    intro b
    exact a ⟨s+j+4,by omega,by unfold alarm;rw [Nat.add_sub_cancel];exact ⟨by omega,b⟩⟩
  obtain ⟨p,h⟩ := e 0
  have f (j : Nat) : fits x (s+j) (advance p j) := by
    induction j with
    | zero => rwa [advance_zero]
    | succ j ih =>
      obtain ⟨q,w⟩ := e (j+1)
      rw [←Nat.add_assoc] at w ⊢
      rw [←advance_add,overlap ih w]
      exact w
  refine ⟨p,fun j => ?_⟩
  have v := f j 0
  simpa only [Fin.val_zero,Nat.add_zero,advance_zero] using v

end Rule30.ForwardLoom.Chorus
