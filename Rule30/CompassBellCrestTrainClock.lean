import Rule30.CompassBellCrestTrainProgram

/-!
Bounded step times independent of both operands. Until the
final pass even the maximum is 29. After its first command,
the fixed slower rate is 1020 ticks per binary command.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Train
open HiddenTile

def pace (j : Nat) :=
  let r := j%18
  if j=0 then 0 else 78*(j/18)+(if r=0 then 18 else if r=1 then 21 else
    if r=2 then 50 else 75+r)

def tick (h j : Nat) :=
  if j≤begin h h then pace j else 78*total h h+21+1020*(j-(begin h h+1))
def scene (a : Input) (j : Nat) := run (board a) (tick a.h j)

theorem earlyRate (j : Nat) :
    pace j<pace (j+1) ∧ pace (j+1)≤pace j+29 := by
  unfold pace;dsimp only
  repeat' first | split | omega

theorem beforeSwitch (h j : Nat) (l : j≤begin h h) :
    tick h j<tick h (j+1) ∧ tick h (j+1)≤tick h j+29 := by
  have x : tick h (j+1)=pace (j+1) := by
    rw [tick]
    split
    · rfl
    rename_i g
    have k : j=18*total h h := by unfold begin at *;omega
    rw [pace];unfold begin at *
    repeat' first | split | omega
  rw [x,tick,if_pos l];exact earlyRate _

theorem afterSwitch (h j : Nat) (l : begin h h<j) :
    tick h (j+1)=tick h j+1020 := by
  rw [tick,tick,if_neg (by omega),if_neg (by omega)];omega

theorem bounded (h j : Nat) :
    tick h j<tick h (j+1) ∧ tick h (j+1)≤tick h j+1020 := by
  by_cases l : j≤begin h h
  · have := beforeSwitch h j l;omega
  have := afterSwitch h j (by omega);omega

theorem strict (h : Nat) {i j : Nat} (l : i<j) : tick h i<tick h j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have z := (bounded h j).1
    rcases Nat.lt_or_eq_of_le (show i≤j by omega) with g|g
    · exact Nat.lt_trans (ih g) z
    rw [g];exact z

theorem beginNow (h : Nat) : tick h 0=0 := by rw [tick,if_pos (Nat.zero_le _)];rfl

theorem terminal (h : Nat) : tick h (checkAt h)+1=time h := by
  rw [tick,if_neg (by unfold checkAt;omega)]
  unfold checkAt time Turn.report Turn.duration Buffer.endTime Buffer.spanTime length space
  omega

def slots (a : Input) (i : Nat) := total a.h i+2*count a.h i+rank a i

variable {a : Input} {i j : Nat}

theorem aligns (l : i<a.h) : visit a i=18*slots a i+3 := by
  have p := Borrow.aligns l
  unfold Borrow.visit Borrow.begin Borrow.slots at p
  unfold visit begin slots
  omega

theorem more (h : Nat) (l : i≤j) : total h i≤total h j := by
  induction j with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le l with m|rfl
    · have := ih (by omega)
      rw [total];omega
    exact Nat.le_refl _

theorem prefinal (l : i<a.h) : visit a i<begin a.h a.h := by
  have q := more a.h (show i+1≤a.h from l)
  rw [total,span] at q
  have p := within a i
  rw [aligns l,slots,begin]
  omega

theorem arrived (l : i<a.h) : tick a.h (visit a i)=Turn.duration (slots a i+1) := by
  rw [tick,if_pos (Nat.le_of_lt (prefinal l)),aligns l,pace,Turn.duration]
  repeat' first | split | omega

theorem order (a : Input) (l : i<j) (u : j<a.h) : visit a i<visit a j := by
  have g := more a.h (show i+1≤j from l)
  have p := within a i
  rw [total,span] at g
  rw [aligns (a:=a) (show i<a.h by omega),aligns u,slots,slots]
  omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Train
