import Rule30.CompassBellCrestClimbBudget

/-!
A subfamily with two delimiters. Every silent pass corresponds
exactly to one of the growing walks. The full comparison series
uses three register gates per pass on this entire subfamily.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb
open Pulse (Word)
open Plan (Target)
open Rise (expand parity weight)
open Aligned (First)

def sample (w : Word) := feed (closed []++closed w)
def Holds (s : target.Frame) (u : Word) := Matches s (phase false) (closed []++closed u)

theorem holds (w : Word) : Holds (target.start (sample w)) w :=
  ⟨rfl,Plan.erase_pack _ _⟩

theorem sampleStep {s : target.Frame} {u : Word} (h : Holds s u) :
    width s=3 ∧ (¬target.reports s ↔ parity false u=false) ∧
    (¬target.reports s → Holds (target.advance s) (expand false u)) := by
  have a := complete false []
  have b := complete false u
  have n : No (phase false) (closed []) := a.2.2.1.mpr rfl
  have r : finalPhase (phase false) (closed [])=phase false := a.1
  have g : ¬target.reports s ↔ parity false u=false := by
    rw [reports h,noAppend,r,and_iff_right n,b.2.2.1]
  refine ⟨?_,g,?_⟩
  · rw [width,rootsOf h,markerAppend,List.length_append,r,a.2.1,b.2.1]
  intro e
  have v := move h
  rw [finalAppend,outputAppend,r,b.1,g.mp e,b.2.2.2 (g.mp e),a.2.2.2 rfl] at v
  exact v

variable {w : Word} {d : Nat}

theorem linked (h : Ready (sample w) d) :
    Rise.Ready w d ∧ ∃ u,Holds (current (sample w) d) u ∧ Rise.Holds (Rise.current w d) u := by
  induction d with
  | zero => exact ⟨fun _ e => by omega,w,holds w,Rise.initial w⟩
  | succ d ih =>
    obtain ⟨g,u,b,r⟩ := ih (fun i l => h i (by omega))
    have v := h d (by omega)
    have t : ¬Rise.target.reports (Rise.current w d) := by
      rw [Rise.parityTest r,(sampleStep b).2.1.mp v];decide
    rw [show current (sample w) (d+1)=target.advance (current (sample w) d) from Aligned.more ..,
      show Rise.current w (d+1)=Rise.target.advance (Rise.current w d) from Aligned.more ..]
    exact ⟨Aligned.Before.next g t,_,(sampleStep b).2.2 v,(Rise.next r t).1⟩

theorem agree (h : Ready (sample w) d) :
    width (current (sample w) d)=3 ∧
    (target.reports (current (sample w) d) ↔ Rise.target.reports (Rise.current w d)) := by
  obtain ⟨_,u,b,r⟩ := linked h
  refine ⟨(sampleStep b).1,?_⟩
  rw [Rise.parityTest r]
  have e := (sampleStep b).2.1
  cases a : parity false u <;> rw [a] at e <;> simp_all

theorem ready : Ready (sample w) d ↔ Rise.Ready w d := by
  constructor
  · exact fun h => (linked h).1
  intro h
  induction d with
  | zero => exact fun _ v => by omega
  | succ d ih =>
    have e := ih (fun i l => h i (by omega))
    exact Aligned.Before.next e (mt (agree e).2.mp (h d (by omega)))

theorem paired : First target (target.start (sample w)) d ↔ Rise.FirstPass w d := by
  constructor
  · rintro ⟨h,g⟩
    exact ⟨ready.mp h,(agree h).2.mp g⟩
  rintro ⟨h,g⟩
  exact ⟨ready.mpr h,(agree (ready.mpr h)).2.mpr g⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb
