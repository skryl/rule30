import Rule30.CompassBellApertureSevenSoundSeries
import Rule30.CompassBellCrestFocusPhysical

/-! The active-low head on each live pulse controls the oscillator.
One intervention is enough to force the four-cell error twelve ticks
later at any miss, or prevent all future errors at a real mark. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Series
open Rotor.Front.Pair.Compass
open Bell.Crest.Scan.Split.Grid.Series (Bank suffix)
open Queue.Tower (trial identity)
open Queue.Tower.Sentry.Canal
open Compare.Series.Wire (localBit)

abbrev plan := Compare.Series.model
abbrev encode := Compare.Series.code

variable {x : Row} {s : CTS.Config plan.prog}

theorem clocked (e : sim.Rel s x) :
    Ticks x ∧ (Request x ↔ plan.marked s) ∧ (Request x ↔ alarmBit.fires (run x 12)) := by
  have z : Ticks x := ((command e (t:=0) (by decide)).1).mpr rfl
  have p : Request x ↔ plan.marked s :=
    (and_iff_right z).trans (Compare.Series.markedNow e)
  exact ⟨z,p,p.trans (reports e).symm⟩

theorem head (e : sim.Rel s x) (q : s.phase=plan.mark) :
    s.tape.head?=some (!x 4) ∧ s.tape.head?=some (run x 10 2) ∧
    s.tape.head?=some (run x 11 1) ∧
    (∀ i<13,s.tape.head?=some (localBit (run x i))) := by
  have z := Compare.Series.Wire.arrival e (!x 4)
  rw [Compare.Series.Wire.original] at z
  have a := Compare.Series.headNow e q
  exact ⟨a,a.trans (congrArg some z.1.symm),a.trans (congrArg some z.2.1.symm),
    fun _ l => Compare.Series.Wire.physical e q l⟩

theorem inspect (e : sim.Rel s x) (v : Bool) :
    let y := trial x 4 (!v)
    (∀ i<12,face (run y i)=beat i) ∧
    (∀ i<13,localBit (run y i)=v) ∧
    face (run y 12)=(false,false,true,!v) := by
  intro y
  have z := Compare.Series.lowerTrial e (!v)
  have h : Quiet y 11 := by
    cases v
    · exact fun i l => Compare.Series.delayed e i (by omega)
    exact (Compare.Series.forced e).2
  refine ⟨fun i g => normal (Quiet.lower (s:=y) (t:=i) (fun j l => h _ (by omega)) z),
    fun i g => Compare.Series.Wire.diagnostic e v g,?_⟩
  have q := h.lower z
  cases v
  · exact normal (q.next (fun g => Compare.Series.delayed e 11 (by decide) ((atZero _).mpr g)))
  exact disturbed q (Compare.Series.forced e).1 rfl

theorem actuate (e : sim.Rel s x) (v : Bool) :
    let y := trial x 4 (!v)
    (∀ i<12,¬alarmBit.fires (run y i)) ∧ (alarmBit.fires (run y 12) ↔ v=true) := by
  intro y
  obtain ⟨p,_,q⟩ := inspect e v
  refine ⟨fun i l g => ordinary _ ((p i l).symm.trans ((alarmBit_iff _).mp g)),?_⟩
  rw [alarmBit_iff,show face (run y 12)=_ from q]
  cases v <;> decide

theorem veto (e : sim.Rel s x) (h : plan.marked s) :
    x 4=false ∧ Rings (trial x 4 true) ∧
      (∀ v,alarmBit.eventually (trial x 4 v) ↔ v=false) := by
  have p := quiet (Compare.Series.lowerTrial e true) (Compare.Series.killed e h)
  refine ⟨(Compare.Series.markedNow e).mpr h,p,?_⟩
  intro v
  cases v
  · exact iff_of_true ⟨12,(actuate e true).2.mpr rfl⟩ rfl
  exact iff_of_false p.safe.1 (by decide)

theorem chosen {a : Bank} {k : Nat} (e : Compare.Series.ready a (Compare.Series.visit a.h k)) :
    let x := Compare.Series.scene a (Compare.Series.visit a.h k)
    Ticks x ∧ (!x 4)=decide (a.qualifies k) ∧
    (alarmBit.fires (run x 12) ↔ a.qualifies k) := by
  have p : sim.Rel (a.atStep (Compare.Series.visit a.h k))
      (Compare.Series.scene a (Compare.Series.visit a.h k)) :=
    ⟨_,_,e,rfl,rfl⟩
  exact ⟨(clocked p).1,Option.some.inj ((head p (a.monitors e)).1.symm.trans (a.decision e)),
    (reports p).trans (a.checked e)⟩

theorem unbounded (n : Nat) :
    ∃ h,n≤Compare.Series.lastSlot h ∧
      Rings (encode.row (suffix h (Compare.Series.lastSlot h)).seed) ∧
      ∀ i<n,encode.row (suffix h i).seed=
        Queue.Tower.Sentry.flip (encode.row (suffix h (i+1)).seed) (Compare.Series.sensor h i) ∧
        Break (encode.row (suffix h i).seed) (13*Compare.Series.visit h i+12) := by
  obtain ⟨h,a,d,b⟩ := Compare.Series.unbounded n
  refine ⟨h,a,quiet (start (initialized _)) d,?_⟩
  intro i l
  have k := Bell.Crest.Scan.Split.Grid.Series.synchronized h i
  exact ⟨(b i l).1,failure (t:=13*Compare.Series.visit h i+11) (start (initialized (suffix h i)))
    (b i l).2 (by omega)
    (by unfold Compare.Series.visit;omega)⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Series
