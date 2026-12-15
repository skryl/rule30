import Rule30.CompassBellApertureSevenSoundPortClashCode
import Rule30.CompassBellCrestRiseSeparate
import Rule30.DrainUnique

/-! One six-phase cyclic tag program. Every signed input has an
exact stationary alarm via its raw counts. For two power-of-two
populations a logarithmic encoding also exhibits a single literal
output bit at every live pass, including every pass on a tie. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Clash
open Watched.Control.Seven.Edge Packet
open Sound.Port (West)
open Stride (lane lowerMany)
open Bell.Crest.Scan

def counts (w : List Bool) := ((Rise.parse w).count true,(Rise.parse w).count false)
def ranks (w : List Bool) := ((counts w).1.log2,(counts w).2.log2)
def unary := code counts
def powers := code ranks

def Pop (w : List Bool) (m n : Nat) := w.count true=2^m ∧ w.count false=2^n

variable {m n j : Nat} {w : List Bool}

theorem allInputs (w : List Bool) :
    Sound.alarmBit.eventually (unary.row (Rise.seed w)) ↔ Rise.reaches (Rise.seed w) := by
  rw [unary,installed,exact,counts,Rise.parsed,Rise.reaches,Rise.classification]

theorem hard :
    ¬Ring.Peak.Color.regular (fun w=>Sound.alarmBit.eventually (unary.row w)) :=
  Rise.nonregular 0 (fun _ _=>allInputs _)

theorem directDrain (w : List Bool) :
    Sound.alarmBit.eventually (unary.row (Rise.seed w)) ↔
      Halts CTS.next CTS.halted (Drain.initial Rise.target (Rise.seed w)) := by
  rw [allInputs,Rise.reaches,Drain.exhaustion]

theorem Pop.row (h : Pop w m n) : powers.row (Rise.seed w)=Clash.row m n := by
  rw [powers,installed,ranks,counts,Rise.parsed,h.1,h.2]
  simp only [Nat.log2_two_pow]

theorem Pop.both (h : Pop w m n) :
    Sound.alarmBit.eventually (powers.row (Rise.seed w)) ↔ Rise.reaches (Rise.seed w) := by
  rw [h.row,exact,Rise.reaches,Rise.classification,h.1,h.2]
  constructor
  · intro g e
    have l := congrArg Nat.log2 e
    simp only [Nat.log2_two_pow] at l
    exact g l
  exact fun g e=>g (by rw [e])

theorem Pop.empty (h : Pop w m n) :
    Sound.alarmBit.eventually (powers.row (Rise.seed w)) ↔
      Halts CTS.next CTS.halted (Drain.initial Rise.target (Rise.seed w)) :=
  h.both.trans (Drain.exhaustion _ _)

theorem Pop.digits (h : Pop w m n) (j : Nat) :
    Rise.operands w j=(decide (j=m),decide (j=n)) := by
  rw [Rise.operands,h.1,h.2,Nat.testBit_two_pow,Nat.testBit_two_pow]
  simp only [eq_comm]

theorem Pop.agree (h : Pop w m n) (j : Nat) :
    Dial.Equal (Rise.table w) j ↔ (j=m ↔ j=n) := by
  rw [Dial.Equal,Rise.tested,h.digits]
  simp

theorem Pop.live (h : Pop w m n) (j : Nat) :
    Rise.Ready w j ↔ m=n ∨ j≤m ∧ j≤n := by
  rw [←Rise.before,Dial.Live]
  constructor
  · intro a
    by_cases l : m<j
    · exact .inl (((h.agree m).mp (a m l)).mp rfl)
    by_cases v : n<j
    · exact .inl (((h.agree n).mp (a n v)).mpr rfl).symm
    exact .inr ⟨by omega,by omega⟩
  intro a i l
  rw [h.agree]
  omega

theorem Pop.display (h : Pop w m n) (g : Rise.Ready w j) :
    let x := powers.row (Rise.seed w)
    Pins (run x (date j)) (Rise.operands w j).1 (Rise.operands w j).2 ∧
    (emission x j=true ↔ Rise.target.reports (Rise.current w j)) := by
  dsimp only
  have v := (h.live j).mp g
  rw [h.row,h.digits,gate v]
  have u := Rise.compare g
  rw [h.agree] at u
  refine ⟨available v,?_⟩
  have r := not_congr u
  rw [Classical.not_not] at r
  rw [←r]
  by_cases a : j=m <;> by_cases b : j=n <;> simp [a,b]

theorem Pop.first (h : Pop w m n) :
    Rise.FirstPass w j ↔ (j=m ∧ j<n) ∨ (j=n ∧ j<m) := by
  rw [←Rise.first,Dial.Fault,Rise.before,h.live,h.agree]
  omega

theorem Pop.signal (h : Pop w m n) (g : Rise.FirstPass w j) :
    let x := powers.row (Rise.seed w)
    Chain.First Rise.target (CTS.initial Rise.target.prog (Rise.seed w)) (Rise.command w j) ∧
    emission x j=true ∧
    Meet.FirstLoss x (date j+(if run x (date j) 8 then 27 else 14)) := by
  have p := h.display g.1
  refine ⟨Rise.firstCommand g,p.2.mpr g.2,?_⟩
  have e : run (powers.row (Rise.seed w)) (date j) 8=(Rise.operands w j).2 := p.1.east
  rw [e,h.digits,h.row]
  rcases (h.first.mp g) with ⟨rfl,l⟩|⟨rfl,l⟩
  · simp only [decide_eq_false (Nat.ne_of_lt l),Bool.false_eq_true,if_false]
    exact westFirst l
  simp only [decide_eq_true rfl,if_true]
  exact eastFirst l

theorem Pop.unique (h : Pop w m n) (e : Sound.alarmBit.eventually (powers.row (Rise.seed w))) :
    ∃t>0,Drain.Final Rise.target (Rise.seed w) t ∧
      ∀u,Drain.Final Rise.target (Rise.seed w) u → t=u := by
  obtain ⟨t,l,f⟩ := Drain.terminal Rise.target _ (h.both.mp e)
  exact ⟨t,l,f,fun u g=>Drain.unique _ _ _ u f g⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Clash
