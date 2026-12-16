import Rule30.CompassBellApertureSevenSoundPortRivetCode
import Rule30.CompassBellApertureSevenSoundPortRivetEdit
import Rule30.CompassBellCrestRiseSeparate
import Rule30.DrainUnique

/-! Every signed walk on the growing six-phase table. The installer
uses binary digits of the two initial populations, and keeps the
original source tape in the arbitrary eastern suffix. Every live
pass has a physical pair and a physical output, even after the
finite controls have ended. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet

open Bell.Crest.Scan

def build (v : List Bool) : Feed := Rise.operands (Rise.parse v)
def size (v : List Bool) := (Rise.parse v).length.log2+1
def walk := code build size
def row (w : List Bool) := walk.row (Rise.seed w)

variable {w : List Bool} {j t : Nat}

theorem installed (v : List Bool) : walk.row v=board (build v) v := by
  apply encoded
  intro i hi
  rw [build,←Rise.tested,Dial.test,List.getElem?_eq_none (by rw [Rise.sizeTable];exact hi)]
  rfl

theorem budget (w : List Bool) :
    (walk.data (Rise.seed w)).length=544+1066*(w.length.log2+1)+(Rise.seed w).length := by
  simp only [walk,code,patch,List.length_ofFn,size,Rise.parsed,leftSize]
  omega

theorem saved (w : List Bool) (j : Nat) : row w (12+↑j)=paper (Rise.seed w) j := by
  rw [row,installed,archive]

theorem ready (w : List Bool) : Stage (row w) (Rise.operands w) := by
  rw [row,installed,build,Rise.parsed]
  exact prepared _ _

theorem live : Live (Rise.operands w) j ↔ Rise.Ready w j := by
  rw [←Rise.before]
  simp only [Live,Dial.Live,Dial.Equal,Rise.tested]

theorem firstPass : Fault (Rise.operands w) j ↔ Rise.FirstPass w j := by
  rw [←Rise.first]
  simp only [Fault,Dial.Fault,Live,Dial.Live,Dial.Equal,Rise.tested]

theorem reports (w : List Bool) : Sound.alarmBit.eventually (row w) ↔
    Rise.reaches (Rise.seed w) := by
  rw [exact (ready w),Rise.reaches,Rise.classification]
  simp only [Rise.operands]
  constructor
  · rintro ⟨i,h⟩ e
    exact h (by rw [e])
  intro h
  apply Classical.byContradiction
  intro e
  exact h (Nat.eq_of_testBit_eq (fun i=>Classical.byContradiction (fun b=>e ⟨i,b⟩)))

theorem breakIff (w : List Bool) : stopped (row w) ↔
    Halts CTS.next CTS.halted (Drain.initial Rise.target (Rise.seed w)) := by
  rw [clock (ready w),reports,Rise.reaches,Drain.exhaustion]

theorem unique (e : Sound.alarmBit.eventually (row w)) :
    ∃s>0,Drain.Final Rise.target (Rise.seed w) s ∧
      ∀u,Drain.Final Rise.target (Rise.seed w) u → s=u := by
  obtain ⟨s,l,f⟩ := Drain.terminal Rise.target _ ((reports w).mp e)
  exact ⟨s,l,f,fun u g=>Drain.unique _ _ _ u f g⟩

theorem hard :
    ¬Ring.Peak.Color.regular (fun v=>Sound.alarmBit.eventually (walk.row v)) :=
  Rise.nonregular 0 (fun _ _=>reports _)

theorem firstTime (w : List Bool) (t : Nat) :
    FirstLoss (row w) t ↔ ∃d,Rise.FirstPass w d ∧ t=date d := by
  rw [timing (ready w)]
  simp only [firstPass]

theorem command (h : Rise.FirstPass w j) :
    Chain.First Rise.target (CTS.initial Rise.target.prog (Rise.seed w)) (Rise.command w j) ∧
      FirstLoss (row w) (date j) :=
  ⟨Rise.firstCommand h,failed (ready w) (firstPass.mpr h)⟩

theorem display (h : Rise.Ready w j) :
    let z := Rise.operands w j
    Pins (run (row w) (26*j+24)) z.1 z.2 ∧
    (run (row w) (date j) 0=false ↔ Rise.target.reports (Rise.current w j)) := by
  have r := reading (ready w) (live.mpr h)
  have v := Rise.compare h
  rw [Dial.Equal,Rise.tested] at v
  have u := not_congr v
  rw [Classical.not_not] at u
  refine ⟨r.1,?_⟩
  rw [r.2.bit,←u]
  cases (Rise.operands w j).1 <;> cases (Rise.operands w j).2 <;> decide

theorem switched (h : Rise.Ready w j) :
    let y := edit (run (row w) (26*j+14))
    (∀t<11,∀i≤0,run y t i=run (row w) (26*j+14+t) i) ∧
    (Sound.alarmBit.fires (run y 11) ↔ ¬Rise.target.reports (Rise.current w j)) := by
  have v := changes (ready w) (live.mpr h)
  have r := reading (ready w) (live.mpr h)
  have u := Rise.compare h
  rw [Dial.Equal,Rise.tested] at u
  refine ⟨v.1,?_⟩
  rw [v.2,r.2.alarm,Classical.not_not,u]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
