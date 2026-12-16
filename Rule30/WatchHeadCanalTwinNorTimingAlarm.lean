import Rule30.WatchHeadCanalTwinNorTimingSource

/-! Local first emptiness and the first absolute site −3 alarm.
The receiver is the same four-tick pattern for every length. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Timing
open Rule30.CyclicScan
open Meter.Thirteen
open TwinGate.Line (Answers)
set_option Elab.async false

def duration (n : Nat) := Write.duration (count n)
def localDate (a : Bool) := 221+13*a.toNat
def date (n m : Nat) (a : Bool) := duration n+localDate a+129*links (count n) m
def seed (n m : Nat) (a b : Bool) (e : Row) :=
  install (code n) (FIFO.initial a b) e m

def Alarms (y : Nat → Row) (n m : Nat) (a b : Bool) :=
  let r := Dial.rows y (duration n) (links (count n) m)
  (∀i,Split.Covers (a,b) i → Dial.readAt r i=(current n a b (commands n+i)).tape) ∧
  ((∃i,Cycle.alarm y i) ↔ halt n a b) ∧
  (b=true → FirstAt (fun i => CTS.halted (current n a b i)) (stop n a) ∧
    Cycle.Miss (Dial.localClock r) (localDate a-174) ∧
    Cycle.Miss y (date n m a)) ∧
  (b=false → Link.Quiet (Dial.localClock r) ∧
    ∀i,y i (-3)=Meter.Thirteen.beat 3 i ∧ ¬Cycle.alarm y i)

theorem alarms {y : Nat → Row} {n m : Nat} {a b : Bool}
    (h : Dial.Executes y (duration n) (links (count n) m) (Dial.input (Dial.bits (a,b)))) :
    Alarms y n m a b := by
  have v : Dial.input (Dial.bits (a,b))=(a,b) := by simp [Dial.input,Dial.bits]
  rw [v] at h
  obtain ⟨g,c,d⟩ := h
  refine ⟨?_,d.trans (outcome n a b).symm,?_,?_⟩
  · intro i e
    rw [future];exact g.1 i e
  · rintro rfl
    refine ⟨first n a,?_,?_⟩
    · rw [show localDate a=Dial.time (Split.stop a) by cases a <;> rfl]
      exact (g.2.2 rfl).2
    rw [show date n m a=Dial.contact (duration n) (links (count n) m) a+8 by
      cases a <;> simp [date,localDate,Dial.contact,Tempo.reach,Tempo.delay] <;> omega]
    exact (c.2.1 rfl).2.2
  intro l
  exact ⟨g.2.1 l,fun i => ⟨(c.2.2 l i).1,(c.2.2 l i).2.2⟩⟩

theorem result (n m : Nat) (a b : Bool) (e : Row) :
    let x := seed n m a b e
    FIFO.Trace x (start (count n) m) (tape n a b) (count n) ∧ Alarms (run x) n m a b := by
  have g := (mounted (code n) (FIFO.initial a b) e m).trace (fits n a b)
  have r := executes (code n) (FIFO.initial a b) e m
  rw [(sizes n).2.2] at g
  rw [(sizes n).2.2,total] at r
  exact ⟨g,alarms r⟩

theorem sameControls (n m : Nat) (a b c d : Bool) (e : Row) (j : Int)
    (u : j≠start (count n) m+10) (v : j≠start (count n) m+6) :
    seed n m a b e j=seed n m c d e j := by
  apply inputs
  · rw [(sizes n).2.2];exact u
  rw [(sizes n).2.2];exact v

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Timing
