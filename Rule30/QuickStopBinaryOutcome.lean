import Rule30.QuickStopBinaryClock

/-! First arrival at the autonomous oscillator. Four-bit tapes
give a physical OR of the two writes. A fifth digit takes priority
over both writes. The case split records proof witnesses only. -/
namespace Rule30.Quick.Stop.Free.Port.Pairs
open Port.Queue (Safe Stable quiet)

abbrev alarm := Port.Queue.alarm

def hot : Tape → Bool
  | .empty => false
  | .four b c => b || c
  | .five _ _ d => d

def busy : Tape → Bool
  | .five b c false => b || c
  | _ => false

def count : Tape → Nat
  | .empty => 13
  | .four false false => 68
  | .four false true => 117
  | .four true false => 98
  | .four true true => 93
  | .five false false false => 44
  | .five false false true => 52
  | .five false true false => 24
  | .five false true true => 35
  | .five true false false => 22
  | .five true false true => 50
  | .five true true false => 24
  | .five true true true => 130

def lock : Tape → Nat
  | .empty => 6
  | .four _ _ => 21
  | .five false false _ => 7
  | .five false true _ => 21
  | .five true false _ => 19
  | .five true true _ => 9

def date (s : Tape) := 11*count s + 32

set_option maxRecDepth 10000
set_option maxHeartbeats 25000000

theorem checked (s : Tape) : clear (load s) (count s)=true ∧
    (hot s=true → choose (sample (Port.raw (load s) (count s)))=2) ∧
    (hot s=false → Safe (load s) (count s) (lock s)) := by
  cases s with
  | empty => decide +kernel
  | four b c => cases b <;> cases c <;> decide +kernel
  | five b c d => cases b <;> cases c <;> cases d <;> decide +kernel

variable (s : Tape)

theorem negative (h : hot s=false) : Stable (start s) :=
  quiet (ready s) (east _ _) ((checked s).2.2 h)

theorem positive (h : hot s=true) :
    First (issued (start s)) (count s) ∧ arrival (start s) (count s)=date s := by
  have y := (checked s).2.1 h
  have e := (checked s).1
  constructor
  · exact (ready s).positive (w:=27) (east _ _) (by decide) e (by rw [y];decide)
  rw [arrival,choice,delay,(ready s).prefix (w:=27) (east _ _) (by decide)
    e (Nat.le_refl _),y,date]
  omega

theorem loss (h : hot s=true) :
    (∀ t<date s,run (start s) t 3=idle t) ∧
    (∀ t,reports (start s) t ↔ t=date s) ∧
    (∀ t,date s≤t → ∃ d,d<34 ∧ run (start s) (t+d) 3≠run (start s) (t+d+11) 3) := by
  rw [←(positive s h).2]
  exact (ready s).break_at (positive s h).1


theorem live : ¬recovers (start s) ↔ hot s=true := by
  rw [(ready s).exact.1]
  constructor
  · intro v
    by_cases h : hot s=true
    · exact h
    have g := negative s (Bool.eq_false_iff.mpr h)
    exact False.elim (((ready s).exact.1.mpr v)
      ⟨0,fun t _ => by rw [g t,g (t+11),period]⟩)
  intro h
  exact ⟨_,(positive s h).1.1⟩

theorem exact (t : Nat) : alarm.fires (run (start s) t) ↔ hot s=true ∧ t=date s := by
  have a := (ready s).armed
  have v : alarm.fires (run (start s) t) ↔ reports (start s) t := by
    rw [alarm,Port.Queue.alarm,a.spot,a.exact_word]
    rfl
  rw [v]
  by_cases e : hot s=true
  · rw [(loss s e).2.1,iff_true_intro e,true_and]
  refine iff_of_false ?_ (fun h => e h.1)
  intro g
  have p := (a.exact_stop.2.2.1.mp ⟨t,g⟩)
  exact e ((live s).mp (a.exact_stop.1.mpr p))

theorem eventual : alarm.eventually (start s) ↔ hot s=true := by
  constructor
  · rintro ⟨t,g⟩;exact ((exact s t).mp g).1
  exact fun h => ⟨_,(exact s _).mpr ⟨h,rfl⟩⟩

end Rule30.Quick.Stop.Free.Port.Pairs
