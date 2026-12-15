import Rule30.CompassBellCrestBorrowSignal

namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow

def phaseTime (r : Nat) := if r<3 then 260*r else 782+3*(r-3)
def pace (j : Nat) := 830*(j/18)+phaseTime (j%18)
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
  unfold tick pace phaseTime
  rcases Nat.lt_or_eq_of_le (show i/18≤j/18 by omega) with g|g <;> repeat' first | split | omega

theorem prefinal (l : i<a.h) : visit a i<a.checkAt := by
  have e := more a.h (show i+1≤a.h from l)
  rw [total] at e
  have p := within a i
  rw [aligns l,date,slots,begin]
  omega

theorem arrived (l : i<a.h) : tick a (visit a i)=830*slots a i+782 := by
  rw [tick,if_pos (prefinal l),pace,aligns l,
    show (18*slots a i+3)/18=slots a i by omega,
    show (18*slots a i+3)%18=3 by omega]
  rfl

theorem liveHead (l : i<a.h) :
    ∃ rs,plan a=headOps a i++HiddenTile.Buffer.pass::rs ∧
      (a.atStep (visit a i)).tape.head?=some
        (scene a (visit a i) (HiddenTile.Buffer.siteAt (headOps a i) rs)) := by
  simp only [scene,arrived l]
  exact generatedHead l

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow
