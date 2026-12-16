import Rule30.TrackChimeTrioBlock
import Rule30.TrackChimeMatch

/-! A block-by-block prefix invariant with arbitrarily many silent blocks. -/
namespace Rule30.TrackChime.Trio
open Beat (Kind kind latest hit low)
set_option Elab.async false
set_option maxHeartbeats 1500000

def rise (d n : Nat) := kind (date d n)=1
def fall (d n : Nat) := kind (date d n)=3
def one (u : Nat → Bool) (d : Nat) := latest u (rise d)
def two (u : Nat → Bool) (d : Nat) := latest u (fun n => fall d n ∧ one u d n)
def done (u : Nat → Bool) (d n : Nat) :=
  ∃i,i<n ∧ u i=true ∧ rise d i ∧ two u d i

def invariant (u : Nat → Bool) (d n : Nat) (s : State) :=
  (s=3 ↔ done u d n) ∧
  (s≠3 → (s=1 ↔ one u d n) ∧ (s=2 ↔ two u d n))

variable {u : Nat → Bool} {d n : Nat} {s : State}

theorem again (u : Nat → Bool) (d n : Nat) :
    done u d (n+1) ↔ done u d n ∨ (u n=true ∧ rise d n ∧ two u d n) := by
  constructor
  · rintro ⟨i,l,p⟩
    by_cases m : i=n
    · exact Or.inr (m ▸ p)
    exact Or.inl ⟨i,by omega,p⟩
  rintro (⟨i,l,p⟩|p)
  · exact ⟨i,by omega,p⟩
  exact ⟨n,by omega,p⟩

theorem fired (h : Kind) (s : State) :
    high h s=3 ↔ s=3 ∨ (h=1 ∧ s=2) := by decide +revert +kernel

theorem matchHigh (h : Kind) (s : State) (a : high h s≠3) :
    (high h s=1 ↔ h=1) ∧ (high h s=2 ↔ h=3 ∧ s=1) :=
  (by decide +kernel : ∀j v,high j v≠3 →
    (high j v=1 ↔ j=1) ∧ (high j v=2 ↔ j=3 ∧ v=1)) _ _ a

theorem updateLow (g : invariant u d n s) (e : u n=false) :
    invariant u d (n+1) s := by
  unfold invariant
  rw [again,one,two,low e,low e]
  simpa only [e,Bool.false_eq_true,false_and,or_false] using g

theorem updateHigh (g : invariant u d n s) (e : u n=true) :
    invariant u d (n+1) (high (kind (date d n)) s) := by
  constructor
  · rw [again,e,eq_self,true_and,fired,←g.1]
    by_cases a : s=3
    · simp [a]
    rw [(g.2 a).2]
    rfl
  intro a
  have l : s≠3 := fun z => a ((fired _ _).mpr (Or.inl z))
  rw [one,two,hit e,hit e,←(g.2 l).1]
  exact matchHigh _ _ a

theorem correct (u : Nat → Bool) (d n : Nat) :
    invariant u d n (scan u d n) := by
  induction n with
  | zero => simp [scan,invariant,done,one,two,latest]
  | succ n ih =>
    rw [scan,latch]
    cases e : u n with
    | false => exact updateLow ih e
    | true => exact updateHigh ih e

theorem finish (u : Nat → Bool) (d n : Nat) :
    scan u d n=3 ↔ done u d n := (correct u d n).1

end Rule30.TrackChime.Trio
