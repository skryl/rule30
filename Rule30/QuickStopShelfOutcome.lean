import Rule30.QuickStopShelfClock

/-! The receipt times fall in three disjoint intervals,
ordered by the first marked command. None of the numbers
in the classification serves as input to the simulator. -/
namespace Rule30.Quick.Stop.Free.Port.Shelf
open Port.Queue (Safe Stable quiet)

abbrev alarm := Port.Queue.alarm

def index (h : Head) : Nat :=
  if h.a then 20 else if h.b then (if h.c then 32 else 38) else if h.c then 71 else 39

def count (s : Tape) := index s.h
def date (s : Tape) := 11*count s + 32

set_option maxRecDepth 10000
set_option maxHeartbeats 18000000

private theorem check (h : Head) : clear (load h) (index h)=true ∧
    ((h.a || h.b || h.c)=true → choose (sample (Port.raw (load h) (index h)))=2) ∧
    ((h.a || h.b || h.c)=false → Safe (load h) (index h) 22) := by
  cases h with
  | mk a b c => cases a <;> cases b <;> cases c <;> decide +kernel

variable (s : Tape)

theorem checked : clear (load s.h) (count s)=true ∧
    (hot s=true → choose (sample (Port.raw (load s.h) (count s)))=2) ∧
    (hot s=false → Safe (load s.h) (count s) 22) := check s.h

theorem bounds : 20≤count s ∧ count s≤71 := by
  unfold count index
  split <;> first | omega | split <;> split <;> omega

theorem smallCone : 35+11*count s<4096 := by have := bounds s;omega

theorem capture (h : hot s=false) : Neutral (run (start s) (11*count s)) := by
  have a := (checked s).2.2 h
  obtain ⟨g,u,_⟩ := (ready s).path (east _ (smallCone s)) (by decide) a.1
  exact g.neutral (i:=⟨22,a.2.1⟩) u a.2.2

theorem negative (h : hot s=false) : Stable (start s) :=
  quiet (ready s) (east _ (by have := smallCone s;omega)) ((checked s).2.2 h)

theorem positive (h : hot s=true) :
    First (issued (start s)) (count s) ∧ arrival (start s) (count s)=date s := by
  have y := (checked s).2.1 h
  have e := (checked s).1
  constructor
  · exact (ready s).positive (w:=27) (east _ (by have := smallCone s;omega)) (by decide) e (by rw [y];decide)
  rw [arrival,choice,delay,(ready s).prefix (w:=27) (east _ (by have := smallCone s;omega)) (by decide)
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

end Rule30.Quick.Stop.Free.Port.Shelf
