import Rule30.ForwardLoomTandemWrites

/-! Unmarked replies restore the correct phase for an arbitrary
further word. -/
namespace Rule30.ForwardLoom.Tandem
open Seam Watched Watched.Control

def verdict (b c : Bool) (w : Word) :=
  if b && c then some 3 else (Seam.first (b || c) w).map (4+·)

theorem semantic (b c : Bool) (w : Word) :
    Seam.first false (sourceWord b c w)=verdict b c w := by
  rw [verdict]
  split
  · rename_i g
    rw [Bool.and_eq_true] at g
    rw [g.1,g.2];rfl
  rename_i g
  exact (continueTag b c (Bool.eq_false_iff.mpr g)).offset w

theorem markedIff (b c : Bool) (w : Word) :
    Halts CTS.next marked (source b c w) ↔ ∃i,verdict b c w=some i := by
  rw [source,Seam.source,semantic]

variable {s : Trial} {w : Word} {i : Nat} (g : s.hit=false)
include g

theorem resumes (w : Word) : Result (writer s w) w (Seam.first s.phase w) :=
  Seam.respond w (complete s g).2

theorem later (e : Seam.first s.phase w=some i) :
    firstGap (writer s w) (date i) ∧ Missing (writer s w) (10*i+10) ∧
      flag (run (writer s w) (date i))=[true,true] := by
  have d := resumes g w
  rw [e,Result] at d
  have f := d.1
  have t : date i=2*(10*i+10) := by unfold date shift;omega
  rw [t] at f
  have h : Clocked (writer s w) := clock_from _ (cadence _)
  exact ⟨t.symm ▸ (h.both f).2,(h.both f).1,d.2⟩

theorem never (e : Seam.first s.phase w=none) :
    ¬doubleLow (writer s w) ∧ ∀j,beat (writer s w) j=true := by
  have d := resumes g w
  rw [e,Result] at d
  obtain ⟨z,a,p⟩ := d
  have h : Clocked (writer s w) := clock_from _ (cadence _)
  have u := h.intact (mt p.eventual.mp a.silent)
  refine ⟨?_,u⟩
  rintro ⟨j,v⟩
  exact Bool.false_ne_true ((Seam.adjacent v).symm.trans (u _))

end Rule30.ForwardLoom.Tandem
