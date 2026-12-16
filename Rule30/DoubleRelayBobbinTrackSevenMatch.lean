import Rule30.DoubleRelayBobbinTrackSevenBlock
import Rule30.TrackChimeMatch

/-! A block-by-block prefix invariant with arbitrarily many silent blocks. -/
namespace Rule30.TrackChime.Seven
open Beat (latest hit low)
open Trio (State)
set_option Elab.async false
set_option maxHeartbeats 1500000

def rise (n : Nat) := active n=true
def one (u : Nat → Bool) := latest u rise
def two (u : Nat → Bool) := latest u (fun n => rise n ∧ one u n)
def done (u : Nat → Bool) (n : Nat) :=
  ∃i,i<n ∧ u i=true ∧ rise i ∧ two u i

def invariant (u : Nat → Bool) (n : Nat) (s : State) :=
  (s=3 ↔ done u n) ∧
  (s≠3 → (s=1 ∨ s=2 ↔ one u n) ∧ (s=2 ↔ two u n))

variable {u : Nat → Bool} {n : Nat} {s : State}

theorem again (u : Nat → Bool) (n : Nat) :
    done u (n+1) ↔ done u n ∨ (u n=true ∧ rise n ∧ two u n) := by
  constructor
  · rintro ⟨i,l,p⟩
    by_cases m : i=n
    · exact Or.inr (m ▸ p)
    exact Or.inl ⟨i,by omega,p⟩
  rintro (⟨i,l,p⟩|p)
  · exact ⟨i,by omega,p⟩
  exact ⟨n,by omega,p⟩

theorem fired (p : Bool) (s : State) :
    high p s=3 ↔ s=3 ∨ (p=true ∧ s=2) := by decide +revert +kernel

theorem matchHigh (p : Bool) (s : State) (a : high p s≠3) :
    (high p s=1 ∨ high p s=2 ↔ p=true) ∧
    (high p s=2 ↔ p=true ∧ (s=1 ∨ s=2)) := by decide +revert +kernel

theorem updateLow (g : invariant u n s) (e : u n=false) :
    invariant u (n+1) s := by
  unfold invariant
  rw [again,one,two,low e,low e]
  simpa only [e,Bool.false_eq_true,false_and,or_false] using g

theorem updateHigh (g : invariant u n s) (e : u n=true) :
    invariant u (n+1) (high (active n) s) := by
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

theorem correct (u : Nat → Bool) (n : Nat) :
    invariant u n (scan u n) := by
  induction n with
  | zero => simp [scan,invariant,done,one,two,latest]
  | succ n ih =>
    rw [scan,latch]
    cases e : u n with
    | false => exact updateLow ih e
    | true => exact updateHigh ih e

theorem finish (u : Nat → Bool) (n : Nat) :
    scan u n=3 ↔ done u n := (correct u n).1

end Rule30.TrackChime.Seven
