import Rule30.CompassBellCrestGridPaceRead

/-!
One command occupies exactly 13 ordinary ticks, including the
initial command and the entire infinite silent computation.
Within each command read the gate at tick 10 and alarm at 11.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Pace
open Bell.Crest.Scan.Split.Grid.Pace (Job port)
open Bell.Crest.Scan.Split.Grid (Before)
abbrev model := Bell.Crest.Scan.Split.Grid.target

def scene (a : Job) (j : Nat) := run (layout a) (13*j)
def gate (a : Job) (j : Nat) := run (scene a j) 10
def sample (a : Job) (j : Nat) := run (scene a j) 11
def ready (a : Job) (j : Nat) := Before a.seed j

variable {a b : Job} {i j : Nat}

theorem yes (p : a.hit) : Watched.Control.First (layout a) (13*a.testAt+11) := by
  rw [show 13*a.testAt+11=206+1677*second a by unfold Job.testAt second;omega]
  apply positive
  unfold first second port
  unfold Job.hit Bell.Crest.Scan.Split.Grid.Input.hit at p;omega

theorem verdict (a : Job) : Watched.alarm.eventually (layout a) ↔ a.hit := by
  rw [layout,reports,result,decide_eq_true_eq]
  unfold first second port Job.hit Bell.Crest.Scan.Split.Grid.Input.hit
  omega

theorem prior (e : ready a j) : Clear (layout a) (13*j+11) := by
  intro t l
  by_cases p : a.hit
  · have h : j≤a.testAt := Nat.le_of_not_gt (fun u => e _ u (a.first p).2)
    exact (yes p).2 _ (by omega)
  exact fun f => p ((verdict a).mp ⟨_,f⟩)

theorem immediate (e : ready a j) :
    Watched.alarm.fires (sample a j) ↔ model.marked (a.atStep j) := by
  rw [sample,scene,←run_add]
  constructor
  · intro f
    have p := (verdict a).mp ⟨_,f⟩
    have h : j≤a.testAt := Nat.le_of_not_gt (fun u => e _ u (a.first p).2)
    rcases Nat.lt_or_eq_of_le h with l|l
    · exact False.elim ((yes p).2 _ (by omega) f)
    rw [l];exact (a.first p).2
  intro m
  have p : a.hit := Classical.byContradiction (fun q => a.quiet q _ m)
  have h : j≤a.testAt := Nat.le_of_not_gt (fun u => e _ u (a.first p).2)
  have k : a.testAt≤j := Nat.le_of_not_gt (fun u => a.live _ u m)
  rw [Nat.le_antisymm h k]
  exact (yes p).1

theorem identifies (p : ready a i) (q : ready b j) (e : scene a i=scene b j) :
    a=b ∧ i=j := by
  have u : Clear (layout a) (13*i) := fun _ l => prior p _ (by omega)
  have v : Clear (layout b) (13*j) := fun _ l => prior q _ (by omega)
  obtain ⟨x,y,w⟩ := Compare.unique u v e
  exact ⟨identity x y,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Pace
