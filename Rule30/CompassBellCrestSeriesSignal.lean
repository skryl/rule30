import Rule30.CompassBellCrestSeriesBase

/-!
A first source report is a first bad comparison somewhere in
that pass. All earlier ticks and silent infinite histories remain
quiet, even after the last installed comparison.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Series
open Pulse (Word)
open Plan (Target)
open Aligned (frame Before First)
open Dial (Stream Equal Quiet Live Fault)
open Watched (alarm)

variable {p : Target} (a : Series p) {w : Word} {d : Nat}

theorem initial (w : Word) : a.tests w≠[] := by
  have z := a.grows w (a.started w)
  change 0<(a.tests w).length at z
  intro g
  rw [g,List.length_nil] at z;omega

theorem silent (h : Before p (p.start w) d) : Quiet (a.lines w d) := by
  induction d with
  | zero => simp [Quiet,lines]
  | succ d ih =>
    have e : Before p (p.start w) d := fun i l => h i (by omega)
    rw [lines,Dial.quiet_append]
    exact ⟨ih e,(a.current w _ e).mpr (h d (by omega))⟩

theorem live (h : Before p (p.start w) d) : Live (a.tests w) (a.elapsed w d) := by
  by_cases e : d≤a.batches w
  · obtain ⟨v,r⟩ := a.lead w e
    rw [tests,r]
    exact Dial.unchanged _ _ (a.silent h) _ (Nat.le_refl _)
  have b : Quiet (a.tests w) := a.silent (fun i l => h i (by omega))
  intro i _
  by_cases q : i<(a.tests w).length
  · exact (Dial.quiet_iff _).mp b i q
  rw [Equal,Dial.test,List.getElem?_eq_none (by omega)];rfl

theorem failed (h : First p (p.start w) d) :
    ∃ i<a.elapsed w (d+1),Fault (a.tests w) i := by
  have b : ¬Quiet (a.lines w (d+1)) := by
    rw [lines,Dial.quiet_append]
    exact fun u => (a.current _ _ h.1).mp u.2 h.2
  obtain ⟨v,e⟩ := a.lead w (show d+1≤a.batches w from a.early _ _ h)
  obtain ⟨i,l,m⟩ := Dial.fails b
  have g : ¬Equal (a.tests w) i := by
    rw [tests,e,Equal,Dial.test,List.getElem?_append_left l]
    exact m
  obtain ⟨j,f⟩ := Dial.prior g
  have t : ¬i<j := fun q => g (f.1 i q)
  exact ⟨j,by unfold elapsed;omega,f⟩

def code := Dial.code a.tests

theorem interval (h : First p (p.start w) d) :
    ∃ i, a.elapsed w d≤i ∧ i<a.elapsed w (d+1) ∧
      Watched.Control.First (a.code.row w) (400*i+301) := by
  obtain ⟨i,l,f⟩ := a.failed h
  rw [code,Dial.encoded]
  exact ⟨i,Nat.le_of_not_gt (fun u => f.2 (a.live h.1 i u)),l,Dial.hit f _⟩

theorem clear (h : Before p (p.start w) d) {t : Nat} (l : t<400*a.elapsed w d) :
    ¬alarm.fires (run (a.code.row w) t) := by
  rw [code,Dial.encoded]
  exact Dial.silent (a.initial w) (a.live h) _ _ l

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Series
