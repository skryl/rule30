import Rule30.CompassBellCrestUniformDepth

/-!
A graph predecessor corresponds to an actual generated one before
the first report. Stabilization therefore bounds the reporting
generation for every input, even with growing unmarked queues.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Uniform.Pattern
open Plan (Target)
open Aligned (Before First frame)
open Pulse (Word)

variable {p : Target} (a : Pattern p)

def present (s : p.Frame) (d : Nat) := ∃ z∈records p s,a.route d z=true

theorem mark (d : Nat) (z : Key p) (h : z.q=p.mark) : a.route d z=true := by
  cases d with
  | zero => exact (a.initial _).mpr h
  | succ d => exact (a.next ..).mpr (.inl h)

theorem immediate (s : p.Frame) (d : Nat) (h : p.reports s) : a.present s d := by
  obtain ⟨z,l,g⟩ := (reports p s).mp h
  exact ⟨_,l,a.mark _ z g⟩

theorem advance (s : p.Frame) (d : Nat) (h : ¬p.reports s) :
    a.present s (d+1) ↔ a.present (p.advance s) d := by
  rw [present,present,a.map s h]
  constructor
  · rintro ⟨z,l,u⟩
    rcases (a.next d z).mp u with e|⟨t,m,b⟩
    · exact False.elim (h ((reports p s).mpr ⟨_,l,e⟩))
    exact ⟨_,List.mem_flatMap.mpr ⟨_,l,m⟩,b⟩
  rintro ⟨t,l,u⟩
  obtain ⟨z,m,b⟩ := List.mem_flatMap.mp l
  exact ⟨_,m,(a.next d z).mpr (.inr ⟨_,b,u⟩)⟩

theorem comparison (s : p.Frame) (d : Nat) :
    a.present s d ↔ ∃ i≤d,p.reports (frame p s i) := by
  induction d generalizing s with
  | zero =>
    constructor
    · rintro ⟨z,l,h⟩
      exact ⟨0,Nat.le_refl _,(reports p s).mpr ⟨_,l,(a.initial z).mp h⟩⟩
    rintro ⟨i,l,h⟩
    rw [show i=0 by omega] at h
    exact a.immediate s _ h
  | succ d ih =>
    by_cases h : p.reports s
    · exact iff_of_true (a.immediate s _ h) ⟨0,Nat.zero_le _,h⟩
    rw [a.advance _ _ h,ih]
    constructor
    · rintro ⟨i,l,g⟩;exact ⟨i+1,by omega,g⟩
    rintro ⟨(_|i),l,g⟩
    · exact False.elim (h g)
    exact ⟨i,by omega,g⟩

theorem early (s : p.Frame) (d : Nat) (h : First p s d) : d<a.stop+1 := by
  obtain ⟨z,l,g⟩ := (a.comparison s d).mpr ⟨d,Nat.le_refl _,h.2⟩
  obtain ⟨i,v,m⟩ := (a.comparison s a.stop).mp ⟨_,l,a.limit d z g⟩
  by_cases u : i<d
  · exact False.elim (h.1 i u m)
  omega

include a in
theorem decidableBound (w : Word) : Halts CTS.next p.marked (CTS.initial p.prog w) ↔
    ∃ i<p.prog.size^4,p.reports (frame p (p.start w) i) := by
  rw [←p.source_start,p.reach_iff]
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨z,l,g⟩ := (a.comparison (p.start w) d).mpr ⟨d,Nat.le_refl _,h⟩
    obtain ⟨i,v,m⟩ := (a.comparison (p.start w) a.stop).mp ⟨_,l,a.limit d z g⟩
    exact ⟨_,Nat.lt_of_le_of_lt v a.fixed.1,m⟩
  rintro ⟨i,_,h⟩
  exact ⟨i,h⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Uniform.Pattern
