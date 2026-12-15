import Rule30.CompassBellCrestSwapProgram

namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Swap

open HiddenTile
open Register (detector)

def pace (j : Nat) := if j<3 then 26*j else (13*j+195)/3
def tick (a : Input) (j : Nat) :=
  if j<a.checkAt then pace j else time a.h-1+(j-a.checkAt)
def scene (a : Input) (j : Nat) := run (board a) (tick a j)

variable {a : Input} {i j : Nat}

theorem beginNow (a : Input) : tick a 0=0 := by
  rw [tick,if_pos (by have := a.bounded;omega)]
  rfl

theorem tickAt (a : Input) : tick a a.checkAt=time a.h-1 := by rw [tick,if_neg (Nat.lt_irrefl _),Nat.sub_self,Nat.add_zero]

theorem strict (a : Input) (l : i<j) : tick a i<tick a j := by
  have z := date a
  have p := (size a).1
  unfold begin at z
  unfold length at p
  unfold tick pace
  repeat' first | split | omega

theorem arrived (l : i<a.h) : tick a (visit a i)=Turn.duration (slots a i+1) := by
  rw [tick,if_pos (prefinal l),pace,aligns l,Turn.duration]
  split <;> omega

theorem common {a b : Input} (h : a.h=b.h) (j : Nat) : tick a j=tick b j := by
  unfold tick Input.checkAt
  rw [h]

theorem atDate (a : Input) (j : Nat) : tick a j+1=time a.h ↔ j=a.checkAt := by
  have v := (size a).1
  have g := tickAt a
  constructor
  · intro d
    rcases Nat.lt_trichotomy j a.checkAt with l|l|l
    · have := strict a l;omega
    · exact l
    have := strict a l;omega
  rintro rfl;omega

theorem report (e : a.Ready j) :
    detector.fires (step (scene a j)) ↔ target.marked (a.atStep j) := by
  rw [scene,←run,exact,Input.test e]
  exact and_congr (atDate _ _) Iff.rfl

theorem prior (e : a.Ready j) {t : Nat} (l : t<tick a j) :
    ¬detector.fires (run (board a) t) := by
  intro u
  obtain ⟨rfl,p⟩ := (exact a t).mp u
  have q := Input.early e p
  have g := tickAt a
  rcases Nat.lt_or_eq_of_le q with b|rfl
  · have := strict a b;omega
  omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Swap
