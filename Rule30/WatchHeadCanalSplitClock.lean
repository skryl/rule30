import Rule30.WatchHeadCanalSplit

/-! Associate each live binary command with a row. The passive
schedule uses the clean-pass lengths and one input projection.
The stationary detector has no access to the schedule. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Split
open Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split

abbrev model := Bell.Crest.Scan.Split.target

def sample (a : Input) (j : Nat) :=
  if j=0 then 0 else if j<a.checkAt then 13*j+11 else report a+13*(j-a.checkAt)
def scene (a : Input) (j : Nat) := run (layout a) (sample a j)

variable {a b : Input} {i j t : Nat}

theorem strict (a : Input) (l : i<j) : sample a i<sample a j := by
  have := a.bounded
  have := enough a.h
  unfold sample report second
  repeat' first | split | omega

theorem onset (a : Input) : sample a a.checkAt=report a := by
  have := a.bounded
  rw [sample,if_neg (by omega),if_neg (by omega),Nat.sub_self,Nat.mul_zero,Nat.add_zero]

theorem prior (e : a.Ready j) : Clear (layout a) (sample a j) := by
  intro t l
  by_cases p : a.hit
  · apply (yes p).2
    rw [←onset]
    rcases Nat.lt_or_eq_of_le (Input.early e p) with g|g
    · exact Nat.lt_trans l (strict a g)
    rwa [g] at l
  exact fun f => p ((verdict a).mp ⟨_,f⟩)


theorem immediate (e : a.Ready j) :
    Watched.alarm.fires (scene a j) ↔ model.marked (a.atStep j) := by
  rw [Input.test e]
  constructor
  · intro f
    have p := (verdict a).mp ⟨_,f⟩
    rcases Nat.lt_or_eq_of_le (Input.early e p) with h|h
    · have l := strict a h
      rw [onset] at l
      exact ((yes p).2 _ l f).elim
    exact ⟨h,p⟩
  rintro ⟨rfl,p⟩
  rw [scene,onset]
  exact (yes p).1

theorem identifies (p : a.Ready i) (q : b.Ready j) (e : scene a i=scene b j) :
    a=b ∧ i=j := by
  obtain ⟨u,v,w⟩ := Compare.unique (prior p) (prior q) e
  have h : a=b := identity u v
  subst b
  refine ⟨rfl,?_⟩
  by_cases l : i<j
  · have := strict a l;omega
  by_cases g : j<i
  · have := strict a g;omega
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Split
