import Rule30.CompassGrowthCounterRacePairTagShiftSchedule

/-!
A simulation for every ordinary command of the two input
families. The orbit is checked at all times from tick zero
through the first empty command, or indefinitely.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift

def alive (w : Tape) (i : Nat) := ∀j<i,¬CTS.halted (source w j)

def scheduled (w : Tape) (z : Row) := ∀i,alive w i → Exact w z i

inductive At : Config → Row → Prop
  | command (w : Tape) (z : Row) (i : Nat) (h : scheduled w z) (a : alive w i) :
      At (source w i) (run z (date i))

variable {c : Config} {z : Row} {k n : Nat} {w : Tape}

theorem At.now (a : At c z) :
    (¬CTS.halted c → c.tape.head?=some (read z)) ∧ (CTS.halted c ↔ detector.fires z) := by
  cases a with
  | command w z i h a => exact ⟨(h i a).head,(h i a).empty⟩

theorem At.advance (a : At c z) (b : ¬CTS.halted c) :
    At (CTS.next c) (run z (duration c)) ∧ Quiet z (duration c) := by
  cases a with
  | command w z i h a =>
    have g : alive w (i+1) := by
      intro j l
      by_cases e : j=i
      · subst j;exact b
      exact a _ (by omega)
    have e : CTS.next (source w i)=source w (i+1) := (next ..).symm
    have p := (h i a).pace
    constructor
    · rw [e,←run_add,p];exact .command w z _ h g
    intro j l
    rw [←run_add]
    exact (h _ g).dark _ (by omega)

def sim : Simulation (@CTS.next program) CTS.halted detector where
  Rel c z := ∃d,d≤97 ∧ At c (run z d) ∧ Quiet z d
  finish := by
    rintro c z ⟨d,_,r,_⟩ h
    exact ⟨d,r.now.2.mp h⟩
  advance := by
    rintro c z ⟨d,_,r,a⟩ h
    obtain ⟨g,q⟩ := r.advance h
    have e : 0<duration c := by unfold duration;split <;> decide
    refine ⟨d+duration c,by omega,⟨0,by decide,?_,fun _ s => False.elim (by omega)⟩,?_⟩
    · rw [run_add,run];exact g
    intro j l
    by_cases p : j<d
    · exact a _ p
    rw [show j=d+(j-d) by omega,run_add]
    exact q _ (by omega)

theorem initialized (h : scheduled w z) : sim.Rel (CTS.initial program w) z := by
  have a : alive w 0 := fun _ l => False.elim (by omega)
  exact ⟨date 0,by decide,.command w z 0 h a,(h 0 a).dark⟩

theorem first (n : Nat) : scheduled (finite n) (dry n) := by
  intro i h
  refine finite_exact (Nat.le_of_not_gt ?_)
  intro l
  apply h _ l
  rw [terminal];rfl

theorem second (h : k≤n) : scheduled (extra n k) (wet n k) := fun i _ => extra_exact h i

theorem finite_result (n : Nat) :
    sim.Rel (CTS.initial program (finite n)) (dry n) ∧
    (Halts CTS.next CTS.halted (CTS.initial program (finite n)) ↔ detector.eventually (dry n)) ∧
    alive (finite n) (8*block n) ∧ CTS.halted (source (finite n) (8*block n)) ∧
    detector.fires (run (dry n) (date (8*block n))) ∧ Quiet (dry n) (date (8*block n)) := by
  have g := initialized (first n)
  have h := finite_exact (Nat.le_refl (8*block n))
  have f : CTS.halted (source (finite n) (8*block n)) := by rw [terminal];rfl
  exact ⟨g,sim.correct g,fun _ l => finite_live l,f,h.empty.mp f,h.dark⟩

theorem extra_result (h : k≤n) :
    sim.Rel (CTS.initial program (extra n k)) (wet n k) ∧
    (Halts CTS.next CTS.halted (CTS.initial program (extra n k)) ↔ detector.eventually (wet n k)) ∧
    (∀j,¬CTS.halted (source (extra n k) j)) ∧ ∀t,¬detector.fires (run (wet n k) t) := by
  have g := initialized (second h)
  exact ⟨g,sim.correct g,extra_live _ _,wet_never h⟩

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
