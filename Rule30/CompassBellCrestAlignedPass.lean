import Rule30.CompassBellCrestAlignedGraph

/-!
A raw occurrence of a one in an admitted phase at depth d is
equivalent to a source report in one of generations zero through d.
In particular the first admitted depth is the exact first reporting
generation. All comparisons after a marked command can be ignored.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Aligned
open Plan (Target)
open Pulse (Word)

variable (p : Target)

def checked (s : p.Frame) (d : Nat) :=
  (roots p s).any (route p (after p s) d)=true

def frame (s : p.Frame) (j : Nat) := iterateSource p.advance s j
def Before (s : p.Frame) (d : Nat) := ∀ j<d, ¬p.reports (frame p s j)
def First (s : p.Frame) (d : Nat) := Before p s d ∧ p.reports (frame p s d)

theorem immediate (s : p.Frame) (d : Nat) (e : p.reports s) : checked p s d :=
  List.any_eq_true.mpr ⟨p.mark,(reports p s).mp e,origin p _ _⟩

theorem reduce (a : Fits p) (s : p.Frame) (d : Nat) (e : ¬p.reports s) :
    checked p s (d+1) ↔ checked p (p.advance s) d := by
  have h := advance p a s e
  rw [checked,checked,h.1,h.2,List.any_flatMap]
  constructor
  · intro g
    obtain ⟨i,u,v⟩ := List.any_eq_true.mp g
    rw [route,Bool.or_eq_true,beq_iff_eq] at v
    rcases v with rfl|v
    · exact False.elim (e ((reports p s).mpr u))
    exact List.any_eq_true.mpr ⟨i,u,v⟩
  intro g
  obtain ⟨i,u,v⟩ := List.any_eq_true.mp g
  exact List.any_eq_true.mpr ⟨i,u,by rw [route,Bool.or_eq_true];exact Or.inr v⟩

theorem comparison (a : Fits p) (s : p.Frame) (d : Nat) :
    checked p s d ↔ ∃ j≤d, p.reports (frame p s j) := by
  induction d generalizing s with
  | zero =>
    constructor
    · intro h
      obtain ⟨i,e,f⟩ := List.any_eq_true.mp h
      rw [route,beq_iff_eq] at f
      rw [f] at e
      exact ⟨0,Nat.le_refl _,(reports p s).mpr e⟩
    rintro ⟨j,l,h⟩
    rw [show j=0 by omega] at h
    exact immediate p s 0 h
  | succ d ih =>
    by_cases g : p.reports s
    · exact iff_of_true (immediate p s _ g) ⟨0,Nat.zero_le _,g⟩
    rw [reduce p a s d g,ih]
    constructor
    · rintro ⟨j,l,h⟩
      exact ⟨j+1,by omega,h⟩
    rintro ⟨(_|j),l,h⟩
    · exact False.elim (g h)
    exact ⟨j,by omega,h⟩

theorem cutoff (a : Fits p) (s : p.Frame) :
    Halts p.advance p.reports s ↔ checked p s (p.prog.size-1) := by
  constructor
  · rintro ⟨d,h⟩
    have g := (comparison p a s d).mpr ⟨d,Nat.le_refl _,h⟩
    obtain ⟨i,u,v⟩ := List.any_eq_true.mp g
    exact List.any_eq_true.mpr ⟨i,u,bound p _ _ _ v⟩
  intro h
  obtain ⟨j,_,g⟩ := (comparison p a s _).mp h
  exact ⟨j,g⟩

theorem early (a : Fits p) (s : p.Frame) {d : Nat} (h : First p s d) :
    d<p.prog.size := by
  have g := (cutoff p a s).mp ⟨d,h.2⟩
  obtain ⟨j,l,e⟩ := (comparison p a s _).mp g
  by_cases u : j<d
  · exact False.elim (h.1 _ u e)
  have := p.prog.positive
  omega

theorem decideAligned (a : Fits p) (w : Word) :
    Halts CTS.next p.marked (CTS.initial p.prog w) ↔
    checked p (p.start w) (p.prog.size-1) := by
  rw [←p.source_start,p.reach_iff,cutoff p a]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Aligned
