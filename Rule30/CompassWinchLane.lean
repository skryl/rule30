import Rule30.CompassTridentAlarm

/-!
One pair starts at the first ordinary Queue opening. Only the physical
positions of three origin walkers persist across successive readings.
A fourth walker is used only during a write.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Winch

open Queue (launch code data budget)
open Queue.Echo (rows)
open Pulse (Word)
open CTS (Program)
open ForwardBounce (Desk)
open ForwardLocal (Fast Live probe)
open Trident (Bank Read Step Sync)

abbrev width (p : Program) := (data p).length
abbrev film (p : Program) (w : Word) := rows (width p) ((code p).row w)
abbrev base (p : Program) (w : Word) := ForwardBounce.start (width p) ((code p).row w)
abbrev Ready (p : Program) (w : Word) := Live p (film p w) (launch 0 w)
abbrev Armed (p : Program) (w : Word) :=
  Trestle.Armed (launch 0 w) (width p) (Ready p w)

def Good (p : Program) (w : Word) (a : Desk) (u : Bank) :=
  ∃ s, Armed p w a s ∧ Sync s u

theorem fast (p : Program) (w : Word) : Fast (launch 0 w) (width p) (Ready p w) :=
  (ForwardLocal.equipped p w).1

theorem start (p : Program) (w : Word) :
    Good p w (base p w) (Trident.initial (width p)) := by
  refine ⟨_,⟨(ForwardLocal.equipped p w).2,?_,0,?_,by simp,?_⟩,Trident.initial_sync _⟩
  · change 0<launch 0 w+1
    omega
  · exact Trestle.positive _ _
  rfl

variable {p : Program} {w : Word} {a b c : Desk} {s u v z : Bank}
  {d i j : Nat} {bit bit' : Option Bool}

theorem step_unique (f : Step d a s b u i) (g : Step d a s c v j) :
    b=c ∧ u=v ∧ i=j := by
  obtain ⟨_,_,q,r,h,m⟩ := f
  obtain ⟨_,_,q',r',h',m'⟩ := g
  obtain ⟨rfl,rfl,e,rfl⟩ := q.unique q'
  have t := ForwardLocal.inject d (h.symm.trans h')
  cases b
  cases c
  exact ⟨(Desk.mk.injEq ..).mpr ⟨t,e,r.symm.trans r'⟩,rfl,m.symm.trans m'⟩

theorem read_unique (f : Read d a s bit b u) (g : Read d a s bit' c v) :
    bit=bit' ∧ b=c ∧ u=v := by
  cases f with
  | one r =>
    cases g with
    | one t =>
      obtain ⟨rfl,rfl,_⟩ := step_unique r t
      exact ⟨rfl,rfl,rfl⟩
    | zero t _ | empty t _ => have := (step_unique r t).2.2;contradiction
  | zero r s =>
    cases g with
    | one t => have := (step_unique r t).2.2;contradiction
    | zero t l =>
      obtain ⟨rfl,rfl,_⟩ := step_unique r t
      obtain ⟨rfl,rfl,_⟩ := step_unique s l
      exact ⟨rfl,rfl,rfl⟩
    | empty t l =>
      obtain ⟨rfl,rfl,_⟩ := step_unique r t
      have := (step_unique s l).2.2;contradiction
  | empty r s =>
    cases g with
    | one t => have := (step_unique r t).2.2;contradiction
    | empty t l =>
      obtain ⟨rfl,rfl,_⟩ := step_unique r t
      obtain ⟨rfl,rfl,_⟩ := step_unique s l
      exact ⟨rfl,rfl,rfl⟩
    | zero t l =>
      obtain ⟨rfl,rfl,_⟩ := step_unique r t
      have := (step_unique s l).2.2;contradiction

theorem Good.ready (g : Good p w a u) : Ready p w a := by
  obtain ⟨_,h,_⟩ := g
  exact h.1

theorem Good.read (g : Good p w a u) (f : ForwardBounce.Read (probe (width p)) a bit b) :
    ∃ v, Read (width p) a u bit b v ∧ Good p w b v := by
  obtain ⟨_,h,m⟩ := g
  obtain ⟨_,t,q⟩ := h.loadRead (fast p w) f
  obtain ⟨_,e,r⟩ := m.read t
  exact ⟨_,e,_,q,r⟩

end Rule30.Rotor.Front.Pair.Compass.Winch
