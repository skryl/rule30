import Rule30.TrackChimeBlock

/-! A prefix invariant for the five states. The prefixes are defined
by the latest high event, with no bound on the intervening silence. -/
namespace Rule30.TrackChime.Beat
set_option Elab.async false
set_option maxHeartbeats 1500000

def latest (u : Nat → Bool) (P : Nat → Prop) (n : Nat) :=
  ∃i,i<n ∧ u i=true ∧ P i ∧ ∀j,i<j → j<n → u j=false

def beginAt (d n : Nat) := kind (date d n)=1 ∨ kind (date d n)=2
def endAt (d n : Nat) := kind (date d n)=3
def riseAt (d n : Nat) := kind (date d n)=1

def one (u : Nat → Bool) (d : Nat) := latest u (beginAt d)
def two (u : Nat → Bool) (d : Nat) := latest u (fun n => endAt d n ∧ one u d n)
def three (u : Nat → Bool) (d : Nat) := latest u (fun n => riseAt d n ∧ two u d n)
def done (u : Nat → Bool) (d n : Nat) :=
  ∃i,i<n ∧ u i=true ∧ endAt d i ∧ three u d i

def invariant (u : Nat → Bool) (d n : Nat) (s : State) :=
  (s=4 ↔ done u d n) ∧
  (s≠4 → ((s=1 ∨ s=3) ↔ one u d n) ∧ (s=2 ↔ two u d n) ∧ (s=3 ↔ three u d n))

variable {u : Nat → Bool} {d n : Nat} {s : State}

theorem low (e : u n=false) (P : Nat → Prop) :
    latest u P (n+1) ↔ latest u P n := by
  constructor
  · rintro ⟨i,l,b,p,r⟩
    have h : i≠n := by rintro rfl;rw [e] at b;contradiction
    exact ⟨i,by omega,b,p,fun j a t => r j a (by omega)⟩
  rintro ⟨i,l,b,p,r⟩
  refine ⟨i,by omega,b,p,?_⟩
  intro j a t
  by_cases m : j=n
  · rwa [m]
  exact r j a (by omega)

theorem hit (e : u n=true) (P : Nat → Prop) :
    latest u P (n+1) ↔ P n := by
  constructor
  · rintro ⟨i,l,_,p,r⟩
    by_cases m : i=n
    · rwa [←m]
    have z := r n (by omega) (by omega)
    rw [e] at z
    contradiction
  exact fun h => ⟨_,by omega,e,h,fun _ _ _ => by omega⟩

theorem again (u : Nat → Bool) (d n : Nat) :
    done u d (n+1) ↔ done u d n ∨ (u n=true ∧ endAt d n ∧ three u d n) := by
  constructor
  · rintro ⟨i,l,p⟩
    by_cases m : i=n
    · exact Or.inr (m ▸ p)
    exact Or.inl ⟨i,by omega,p⟩
  rintro (⟨i,l,p⟩|p)
  · exact ⟨i,by omega,p⟩
  exact ⟨n,by omega,p⟩

theorem fired (h : Kind) (s : State) :
    high h s=4 ↔ s=4 ∨ (h=3 ∧ s=3) := by decide +revert +kernel

theorem matchHigh (h : Kind) (s : State) (a : high h s≠4) :
    ((high h s=1 ∨ high h s=3) ↔ h=1 ∨ h=2) ∧
    (high h s=2 ↔ h=3 ∧ (s=1 ∨ s=3)) ∧ (high h s=3 ↔ h=1 ∧ s=2) :=
  (by decide +kernel : ∀j v, high j v≠4 →
    ((high j v=1 ∨ high j v=3) ↔ j=1 ∨ j=2) ∧
    (high j v=2 ↔ j=3 ∧ (v=1 ∨ v=3)) ∧ (high j v=3 ↔ j=1 ∧ v=2)) _ _ a

theorem updateLow (g : invariant u d n s) (e : u n=false) :
    invariant u d (n+1) s := by
  unfold invariant
  rw [again,one,two,three,low e,low e,low e]
  simpa only [e,Bool.false_eq_true,false_and,or_false] using g

theorem updateHigh (g : invariant u d n s) (e : u n=true) :
    invariant u d (n+1) (high (kind (date d n)) s) := by
  constructor
  · rw [again,e,eq_self,true_and,fired,←g.1]
    by_cases a : s=4
    · simp [a]
    rw [(g.2 a).2.2]
    rfl
  intro a
  have l : s≠4 := fun z => a ((fired _ _).mpr (Or.inl z))
  obtain ⟨p,q,r⟩ := g.2 l
  rw [one,two,three,hit e,hit e,hit e,←p,←q]
  exact matchHigh _ _ a

theorem correct (u : Nat → Bool) (d n : Nat) :
    invariant u d n (scan u d n) := by
  induction n with
  | zero =>
    simp [scan,invariant,done,one,two,three,latest]
  | succ n ih =>
    rw [scan,latch]
    cases e : u n with
    | false => exact updateLow ih e
    | true => exact updateHigh ih e

theorem finish (u : Nat → Bool) (d n : Nat) :
    scan u d n=4 ↔ done u d n := (correct u d n).1

end Rule30.TrackChime.Beat
