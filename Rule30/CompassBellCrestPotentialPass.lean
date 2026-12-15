import Rule30.CompassBellCrestPotentialTable

/-!
Propagation along the finite graph follows actual generations
up to the first report. Earlier graph paths have an actual
witness even though later outgoing edges can be ignored.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Potential.Law
open Plan (Target)
open Aligned (Before First frame)
open Pulse (Word)

variable {p : Target} (a : Law p) (e : p.Phase)

def present (s : p.Frame) (d : Nat) := ∃ z∈a.nodes s,(a.graph e).route d z=true

theorem first (z : Edge p) : (a.graph e).route 0 z=true ↔ z.1=p.mark :=
  ((a.graph e).initial z).trans beq_iff_eq

theorem next (d : Nat) (z : Edge p) :
    (a.graph e).route (d+1) z=true ↔
      z.1=p.mark ∨ ∃ t∈a.children e z,(a.graph e).route d t=true :=
  ((a.graph e).next d z).trans (or_congr beq_iff_eq Iff.rfl)

theorem immediate (s : p.Frame) (d : Nat) (h : p.reports s) : a.present e s d := by
  obtain ⟨z,l,g⟩ := (a.report s).mp h
  refine ⟨_,l,?_⟩
  cases d with
  | zero => exact (a.first _ _).mpr g
  | succ d => exact (a.next ..).mpr (.inl g)

theorem advance (s : p.Frame) (d : Nat) (u : a.Ready e s) (h : ¬p.reports s) :
    a.present e s (d+1) ↔ a.present e (p.advance s) d := by
  rw [present,present,(a.step _ _ u h).2]
  constructor
  · rintro ⟨z,l,b⟩
    rcases (a.next e d z).mp b with f|⟨t,m,g⟩
    · exact False.elim (h ((a.report s).mpr ⟨_,l,f⟩))
    exact ⟨_,List.mem_flatMap.mpr ⟨_,l,m⟩,g⟩
  rintro ⟨t,l,g⟩
  obtain ⟨z,m,b⟩ := List.mem_flatMap.mp l
  exact ⟨_,m,(a.next e d z).mpr (.inr ⟨_,b,g⟩)⟩

theorem comparison (s : p.Frame) (d : Nat) (u : a.Ready e s) :
    a.present e s d ↔ ∃ i≤d,p.reports (frame p s i) := by
  induction d generalizing s with
  | zero =>
    constructor
    · rintro ⟨z,l,h⟩
      exact ⟨0,Nat.le_refl _,(a.report s).mpr ⟨_,l,(a.first e z).mp h⟩⟩
    rintro ⟨i,l,h⟩
    rw [show i=0 by omega] at h
    exact a.immediate e s _ h
  | succ d ih =>
    by_cases h : p.reports s
    · exact iff_of_true (a.immediate e s _ h) ⟨0,Nat.zero_le _,h⟩
    rw [a.advance _ _ _ u h,ih _ (a.step _ _ u h).1]
    constructor
    · rintro ⟨i,l,g⟩;exact ⟨i+1,by omega,g⟩
    rintro ⟨(_|i),l,g⟩
    · exact False.elim (h g)
    exact ⟨i,by omega,g⟩

theorem early (w : Word) (d : Nat) (h : First p (p.start w) d) : d<a.height := by
  have f (k : Nat) := a.comparison _ _ k (a.initial w).1
  obtain ⟨z,l,g⟩ := (f d).mpr ⟨d,Nat.le_refl _,h.2⟩
  obtain ⟨i,v,m⟩ := (f _).mp ⟨_,l,(a.graph _).limit d z g⟩
  by_cases u : i<d
  · exact False.elim (h.1 i u m)
  have t := a.stops (a.bias w)
  omega

include a in
theorem bounded (w : Word) : Halts CTS.next p.marked (CTS.initial p.prog w) ↔
    ∃ i<p.prog.size^2,p.reports (frame p (p.start w) i) := by
  rw [←p.source_start,p.reach_iff]
  constructor
  · rintro ⟨d,h⟩
    have f (k : Nat) := a.comparison _ _ k (a.initial w).1
    obtain ⟨z,l,g⟩ := (f d).mpr ⟨d,Nat.le_refl _,h⟩
    obtain ⟨i,v,m⟩ := (f _).mp ⟨_,l,(a.graph _).limit d z g⟩
    exact ⟨_,Nat.lt_of_le_of_lt v (Nat.lt_of_lt_of_le (a.stops _) a.bound),m⟩
  rintro ⟨i,_,h⟩
  exact ⟨i,h⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Potential.Law
