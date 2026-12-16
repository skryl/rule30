import Rule30.CompassBellApertureSevenSoundPortRivetLoopCode
import Rule30.CompassBellApertureSevenSoundPortRivetHigh

/-! A growing tag computation requiring no fresh controller block
per high-high comparison. One population has all its low k bits
set. Each initial zero among the other k bits independently
toggles a single cell of a fixed, recurrent high comparator. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Loop
open Bell.Crest.Scan

def Domain (w : List Bool) (k : Nat) :=
  w.count true=ones k ∧ w.count false<2^k
def width (v : List Bool) := ((Rise.parse v).count true+1).log2
def send (v : List Bool) : Requests :=
  fun j=>decide (j<width v) && !((Rise.parse v).count false).testBit j
def walk := code send width
def tape (w : List Bool) := walk.row (Rise.seed w)

theorem bounded (v : List Bool) : Short (send v) (width v) :=
  fun i l=>by simp [send,show ¬i<width v by omega]

theorem installed (w : List Bool) : tape w=load (send (Rise.seed w)) := encoded _ _ (bounded _)

variable {w : List Bool} {k j : Nat}

theorem widthEq (h : Domain w k) : width (Rise.seed w)=k := by
  rw [width,Rise.parsed,h.1,ones,Nat.sub_add_cancel (Nat.two_pow_pos k),Nat.log2_two_pow]

theorem sends (h : Domain w k) (j : Nat) :
    send (Rise.seed w) j=true ↔ (Rise.operands w j).1≠(Rise.operands w j).2 := by
  rw [send,widthEq h,Rise.parsed,Rise.operands,h.1,ones,Nat.testBit_two_pow_sub_one]
  by_cases d : j<k
  · simp [d]
  have g := Nat.lt_of_lt_of_le h.2 (Nat.pow_le_pow_right (by decide : 0<2) (by omega : k≤j))
  simp [d,Nat.testBit_lt_two_pow g]

theorem live (h : Domain w k) (j : Nat) : Before (send (Rise.seed w)) j ↔ Rise.Ready w j := by
  rw [←Rivet.live]
  unfold Before Live
  constructor
  · intro g i l
    apply Classical.byContradiction
    intro e
    exact Bool.false_ne_true ((g i l).symm.trans ((sends h i).mpr e))
  intro g i l
  exact Bool.eq_false_iff.mpr (fun f=>(sends h i).mp f (g i l))

theorem start (h : Domain w k) (j : Nat) : Start (send (Rise.seed w)) j ↔ Rise.FirstPass w j := by
  rw [←Rivet.firstPass,Start,Fault,live h j,Rivet.live,sends h j]

theorem pass (h : Domain w k) (v : Rise.Ready w j) :
    run (tape w) (date j) 0=false ↔ Rise.target.reports (Rise.current w j) := by
  rw [installed,(projection ((live h j).mpr v)).2,(show ∀u : Bool,(!u)=false ↔ u=true by decide),sends h j]
  have g := Rise.compare v
  rw [Dial.Equal,Rise.tested] at g
  exact (not_congr g).trans (Classical.not_not)

theorem operands (h : Domain w k) (v : Rise.Ready w j) (l : j<k) :
    let z := Rise.operands w j
    Pins (run (tape w) (26*j+24)) z.1 z.2 := by
  have f := (projection ((live h j).mpr v)).1
  rw [send,widthEq h,Rise.parsed,decide_eq_true l,Bool.true_and,Bool.not_not] at f
  rw [installed,Rise.operands,h.1,ones,Nat.testBit_two_pow_sub_one,decide_eq_true l]
  exact f

theorem verdict (h : Domain w k) :
    alarm.eventually (tape w) ↔ Rise.reaches (Rise.seed w) := by
  rw [installed,exact,←reports, Rivet.exact (ready w)]
  simp only [sends h]

theorem drain (h : Domain w k) :
    alarm.eventually (tape w) ↔ Halts CTS.next CTS.halted (Drain.initial Rise.target (Rise.seed w)) := by
  rw [verdict h,Rise.reaches,Drain.exhaustion]

theorem timing (h : Domain w k) (t : Nat) :
    Loss (tape w) t ↔ ∃i,Rise.FirstPass w i ∧ t=date i := by
  rw [installed,time]
  simp only [start h]

theorem command (h : Domain w k) (v : Rise.FirstPass w j) :
    Loss (tape w) (date j) ∧
      Chain.First Rise.target (CTS.initial Rise.target.prog (Rise.seed w)) (Rise.command w j) :=
  ⟨(timing h _).mpr ⟨_,v,rfl⟩,Rise.firstCommand v⟩

theorem equal (h : Domain w k) (a : w.count true=w.count false) : tape w=base := by
  rw [installed]
  apply idle
  intro j
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,sends h,Rise.operands,a]
  simp

end Loop

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
