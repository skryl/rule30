import Rule30.CompassBellCrestGridActive

/-!
A passive correspondence for the binary commands. No comparison
result is needed to select the ticks. All operands of a given size share the same
candidate command and positive ticks before it.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Input
open Watched (alarm)
open Watched.Control.Seven (wall)
open Watched.Control.Seven.Edge (Closed)

def original (a : Input) : Split.Input := ⟨a.h,a.m,a.n,a.left,a.right⟩
def row (a : Input) := board a.h a.m a.n
def time (a : Input) (j : Nat) :=
  if j=0 then 0 else if j<a.checkAt then 7*j+2 else deadline a.h a.m+7*(j-a.checkAt)
def scene (a : Input) (j : Nat) := run a.row (a.time j)
def Ready (a : Input) (j : Nat) := Before a.seed j

variable {a : Input} {i j t : Nat}

theorem strict (a : Input) (l : i<j) : a.time i<a.time j := by
  have := a.bounded
  have := enough a.h a.m
  unfold time
  repeat' first | split | omega

theorem timeAt (a : Input) : a.time a.checkAt=deadline a.h a.m := by
  have := a.bounded
  rw [time,if_neg (by omega),if_neg (by omega),Nat.sub_self,Nat.mul_zero,Nat.add_zero]

theorem early (e : a.Ready j) (p : a.hit) : j≤a.checkAt := by
  by_cases l : a.checkAt<j
  · exact False.elim (e _ l (a.first p).2)
  omega

theorem prior (e : a.Ready j) (l : t<a.time j) : ¬alarm.fires (run a.row t) := by
  by_cases p : a.hit
  · have g : a.time j≤deadline a.h a.m := by
      rcases Nat.lt_or_eq_of_le (early e p) with v|v
      · rw [←timeAt];exact Nat.le_of_lt (a.strict v)
      rw [v,timeAt];omega
    exact (Split.first _ _ _ p).2 _ (by omega)
  exact fun f => Split.silent _ _ _ (Nat.le_of_not_gt p) ⟨_,f⟩

theorem test (e : a.Ready j) : target.marked (a.atStep j) ↔ j=a.checkAt ∧ a.hit := by
  constructor
  · intro v
    have p : a.hit := Classical.byContradiction (fun g => a.quiet g j v)
    exact ⟨Nat.le_antisymm (early e p) (Nat.le_of_not_gt (fun l => a.live j l v)),p⟩
  rintro ⟨rfl,p⟩
  exact (a.first p).2

theorem immediate (e : a.Ready j) : alarm.fires (a.scene j) ↔ target.marked (a.atStep j) := by
  rw [test e]
  constructor
  · intro f
    have p := (compares a.h a.m a.n).mp ⟨_,f⟩
    rcases Nat.lt_or_eq_of_le (early e p) with v|v
    · have l := a.strict v
      rw [timeAt] at l
      exact False.elim ((Split.first _ _ _ p).2 _ l f)
    exact ⟨v,p⟩
  rintro ⟨rfl,p⟩
  rw [scene,timeAt]
  exact (Split.first _ _ _ p).1

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Input
