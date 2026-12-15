import Rule30.CompassBellCrestGridControl

/-!
The passive command correspondence is an arithmetic function
of the common clock, first operand and index. Before the fixed
comparison command all times are even independent of that operand.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Input
open Watched (alarm)

def tick (h m j : Nat) : Nat :=
  if j=0 then 0 else if j<epoch h then 7*j+2 else deadline h m+7*(j-epoch h)

variable {a b : Input} {i j : Nat}

theorem calendar (a : Input) (j : Nat) : a.time j=tick a.h a.m j := rfl

theorem common (h : a.h=b.h) (l : j<epoch a.h) :
    a.time j=b.time j ∧ a.checkAt=b.checkAt := by
  rw [calendar,calendar,←h,tick,tick,if_pos l,if_pos l,checkAt,checkAt,←h]
  exact ⟨rfl,rfl⟩

theorem same (h : a.h=b.h) (m : a.m=b.m) (j : Nat) : a.time j=b.time j := by
  rw [calendar,calendar,h,m]

theorem visits (a : Input) (j : Nat) (l : j≤epoch a.h) : a.Ready j :=
  fun _ e => a.live _ (Nat.lt_of_lt_of_le e l)

theorem identified (p : a.Ready i) (q : b.Ready j) (e : a.scene i=b.scene j) :
    a=b ∧ i=j := by
  obtain ⟨x,y⟩ := Split.Input.unique (a:=a.original) (b:=b.original) (t:=a.time i)
    (u:=b.time j) (fun _ => prior p) (fun _ => prior q) e
  have z : a=b := by
    cases a;cases b
    simp only [original,Split.Input.mk.injEq] at x
    obtain ⟨rfl,rfl,rfl⟩ := x
    rfl
  subst b
  refine ⟨rfl,?_⟩
  rcases Nat.lt_trichotomy i j with l|l|l
  · have := a.strict l;omega
  · exact l
  have := a.strict l;omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Input
