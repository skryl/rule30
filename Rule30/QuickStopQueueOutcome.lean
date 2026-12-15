import Rule30.QuickStopQueueClock

/-! Trial-by-trial classification. The input layout is the
same on all seven tapes. The numbers below are verification
witnesses only and are absent from the encoding. -/
namespace Rule30.Quick.Stop.Free.Port.Queue
open Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway (Tape)

def hot : Tape → Bool
  | .single b | .pair _ b => b
  | .empty => false

def count : Tape → Nat
  | .single true => 56
  | .pair false true => 33
  | .pair true true => 79
  | .pair true false => 26
  | _ => 25

def lock : Tape → Nat
  | .single false => 3
  | .pair true false => 18
  | _ => 8

def date (s : Tape) := 11*count s + 32

def Stable (x : Row) := ∀ t,run x t 3=idle t

abbrev Safe (z n i : Nat) :=
  clear z n=true ∧ i<(state false).size ∧ Port.raw z n%2^35=(state false).get i

set_option maxRecDepth 6000
set_option maxHeartbeats 15000000

theorem checked (s : Tape) : clear (load s) (count s)=true ∧
    (hot s=true → choose (sample (Port.raw (load s) (count s)))=2) ∧
    (hot s=false → Safe (load s) (count s) (lock s)) := by
  cases s with
  | empty => decide +kernel
  | single a => cases a <;> decide +kernel
  | pair a b => cases a <;> cases b <;> decide +kernel

theorem quiet {x : Row} {z n i : Nat} (a : Primed x)
    (v : Upper x (35+11*n) z) (h : Safe z n i) : Stable x := by
  obtain ⟨g,u,e⟩ := a.path v (by decide) h.1
  have b := g.neutral (i:=⟨i,h.2.1⟩) u h.2.2
  intro t
  by_cases l : t<11*n
  · exact a.running e l
  have r := b.running.1 (t-11*n)
  rw [←run_add,show 11*n+(t-11*n)=t by omega,idle,
    show (t-11*n)%11=t%11 by omega] at r
  exact r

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

def alarm := Signal.now.alarm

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
    rw [alarm,a.spot,a.exact_word]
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

end Rule30.Quick.Stop.Free.Port.Queue
