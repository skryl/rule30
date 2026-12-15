import Rule30.CompassBellCrestTempoFieldCarryRecurTile

/-! The very same vertical word as Oak works on the shorter
period. Recognition checks every start position with no external
launch schedule. A pair of consecutive reports is a marked signal. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur
open Pulse (Word)
open Rule30.HiddenTile
open Oak (station wave found)

def anchor (k : Nat) := period*k+9184
def signal (r : Nat → Row) (t : Nat) := found r t ∧ found r (t+period)
def sectionAt (r : Nat → Row) (a : Nat) (b : Bool) :=
  ∀i≤121714,r (a+i) Oak.station=wave b i
def Signals (r : Nat → Row) (b : Nat → Bool) := ∀k,sectionAt r (anchor k) (b k)
def align (r : Nat → Row) (a : Nat) (i : Nat) := r (a+i-Oak.anchor 1)

variable {r : Nat → Row} {a t k : Nat} {b : Nat → Bool} {u : Bool}

theorem shifted (g : sectionAt r a u) : Oak.interval (align r a) 1 u := by
  intro i hi
  rw [align,show a+(Oak.anchor 1+i)-Oak.anchor 1=a+i by omega,g _ hi]

theorem moved (h : found r t) (l : a≤t+Oak.anchor 1) :
    found (align r a) (t+Oak.anchor 1-a) := by
  intro i hi
  rw [align,show a+(t+Oak.anchor 1-a+i)-Oak.anchor 1=t+i by omega,h _ hi]

theorem outside (g : sectionAt r a u) (h : found r t)
    (l : t≤a) (p : a≤t+31290) : False := by
  have e : Oak.anchor 1=165971 := rfl
  exact Oak.noAnchor (shifted g) (moved h (by omega)) (by omega) (by omega)

theorem inside (g : sectionAt r a u) (h : found r t)
    (l : a≤t) (p : t≤a+121713) : t=a+45 ∧ u=true := by
  have e := Oak.since (shifted g) (moved h (by omega)) (by omega) (by omega)
  exact ⟨by omega,e.2⟩

theorem positive (g : sectionAt r a true) : found r (a+45) := by
  intro i hi
  rw [Nat.add_assoc]
  exact g (45+i) (by omega)

theorem Signals.read (g : Signals r b) :
    found r t ↔ ∃k,t=anchor k+45 ∧ b k=true := by
  constructor
  · intro h
    have e : 9184<t := by
      by_cases l : 9184<t
      · exact l
      exact False.elim (outside (g 0) h (by unfold anchor;omega) (by unfold anchor;omega))
    let k := (t-9184)/period
    have r : anchor k≤t ∧ t<anchor (k+1) := by unfold anchor k period;omega
    by_cases q : t≤anchor k+121713
    · exact ⟨k,inside (g k) h r.1 q⟩
    exact False.elim (outside (g (k+1)) h (by omega) (by unfold anchor period at *;omega))
  rintro ⟨i,rfl,f⟩
  exact positive (f ▸ g i)

theorem Signals.pair (g : Signals r b) :
    signal r t ↔ ∃k,t=anchor k+45 ∧ b k=true ∧ b (k+1)=true := by
  rw [signal,g.read,g.read]
  constructor
  · rintro ⟨⟨i,rfl,e⟩,j,f,p⟩
    rw [show j=i+1 by unfold anchor period at f;omega] at p
    exact ⟨i,rfl,e,p⟩
  rintro ⟨i,rfl,e,f⟩
  exact ⟨⟨i,rfl,e⟩,i+1,by unfold anchor period;omega,f⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur
