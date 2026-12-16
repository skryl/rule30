import Rule30.CopperGuardBeaconBoot

/-!
A single high raw cell on phase six identifies the first empty
visit. The only phase is command rank mod 24, including during
loading. The appointment chain remains an unbounded reader.
-/
namespace Rule30.Copper.GuardBeacon
open Rotor.Front.Pair.Compass
open CTS (Program halted)
open Pulse (Word)
open Queue.Flare.Focus.Path (live state)
open GuardSentinel (input socket key content film whenAt seed)

variable (p : Program) (w : Word)

def high (k u : Nat) :=
  let t := whenAt p w u
  let z := (board p w).tap (k+1)-(socket p w).station
  run (seed p w) t (z+↑t)=true

def fires (k u : Nat) := k%24=6 ∧ high p w k u
def detects := ∃ k u,Visit p w k u ∧ fires p w k u

theorem source (i u : Nat) :
    Visit p w (key p w i) u ↔ live p w i ∧ u=date p w (key p w i) := by
  constructor
  · intro a
    obtain ⟨e,g⟩ := authentic p w a
    have l := GuardSentinel.trace p w _ e
    exact ⟨((GuardSentinel.command p w i _).mp l).1,g⟩
  rintro ⟨h,rfl⟩
  exact trace p w _ (GuardSentinel.reaches p w i h)

theorem pulse {i u : Nat} (a : Visit p w (key p w i) u) :
    high p w (key p w i) u ↔ halted (state p w i) := by
  change film p w u ((board p w).tap (key p w i+1))=true ↔ _
  rw [(physical p w a).2.1,content]
  have h := guard (board p w) (key p w i) (state p w i).tape
  rw [rawHead] at h
  exact h

theorem marked {k u : Nat} (a : Visit p w k u) :
    fires p w k u ↔ ∃ i,k=key p w i ∧ halted (state p w i) := by
  constructor
  · rintro ⟨f,h⟩
    change film p w u ((board p w).tap (k+1))=true at h
    have y := (physical p w a).2.1
    obtain ⟨i,rfl⟩ := locate p w k f (y.symm.trans h)
    exact ⟨i,rfl,(pulse p w a).mp h⟩
  rintro ⟨i,rfl,h⟩
  exact ⟨(keyLaw p w i).2,(pulse p w a).mpr h⟩

theorem criterion : detects p w ↔ Halts CTS.next halted (CTS.initial p w) := by
  constructor
  · rintro ⟨k,u,a,h⟩
    obtain ⟨i,_,e⟩ := (marked p w a).mp h
    exact ⟨i,e⟩
  intro e
  obtain ⟨i,g,h⟩ := GuardSentinel.firstEmpty p w e
  have a := (source p w i _).mpr ⟨g,rfl⟩
  exact ⟨_,_,a,(marked p w a).mpr ⟨i,rfl,h⟩⟩

theorem unique {k j u v : Nat} (a : Visit p w k u) (g : fires p w k u)
    (b : Visit p w j v) (h : fires p w j v) : k=j ∧ u=v := by
  obtain ⟨x,rfl,e⟩ := (marked p w a).mp g
  obtain ⟨y,rfl,f⟩ := (marked p w b).mp h
  obtain ⟨l,rfl⟩ := (source p w x _).mp a
  obtain ⟨m,rfl⟩ := (source p w y _).mp b
  rcases Nat.lt_trichotomy x y with s|s|s
  · exact False.elim (m x s e)
  · subst y;exact ⟨rfl,rfl⟩
  exact False.elim (l y s f)

end Rule30.Copper.GuardBeacon
