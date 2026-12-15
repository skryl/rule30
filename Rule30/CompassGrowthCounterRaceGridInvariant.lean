import Rule30.CompassGrowthCounterRaceGridWatch

/-!
An instruction checkpoint records the one physical row at
which the PC acts. The proof uses an absolute date to locate
that row. The reader only counts the current short transit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Grid
open Stop (detector)
open Rebound (digit scan)

def check (b : Board) (x m i : Nat) := b.date x m + scan i
def west (b : Board) (x m i : Nat) := b.date x m + backTime m i

structure Turn (b : Board) (x m k : Nat) : Prop where
  room : Room b x m
  zero : digit m=0
  later : Ready b 0 (quote x m) k

inductive At : State → Int → Row → Prop where
  | enter {b x m k} (a : Ready b x m k) :
      At (root x m) (east x) (b.atTick (b.date x m))
  | beginY {b m k} (a : Ready b 0 m k) :
      At (beginY m) 0 (b.atTick (b.date 0 m+25))
  | debit {b x m i k} (a : Ready b x m k) (p : 0<i) (l : i≤m) :
      At (debit x m i) (spot x i) (b.atTick (check b x m i))
  | credit {b x m i k} (a : Ready b x m k) (l : i<m) (d : digit i=2) :
      At (credit x m i) (spot x i+1) (b.atTick (check b x m i+1))
  | back {b x m i k} (a : Turn b x m k) (l : i≤quote x m) :
      At (back x m i) (reach x m i) (b.atTick (west b x m i))
  | refill {b x m i k} (a : Turn b x m k) (l : i<quote x m) :
      At (refill x m i) (reach x m i-1) (b.atTick (west b x m i+1))
  | stop {j x z} (g : detector.eventually z) : At (stop x) j z
  | grow {j x z} (g : ¬detector.eventually z) : At (grow x) j z

def Advances (c : State) (j : Int) (z : Row) : Prop :=
  ∃k j',Follows c.pc j z (single c).pc j' k ∧ At (single c) j' (run z k) ∧
    ∀n<k,¬detector.fires (run z n)

variable {b : Board} {x m i k : Nat}

theorem At.finish {c : State} {j : Int} {z : Row} (a : At c j z) (l : done c) :
    detector.eventually z := by
  rw [live] at l
  cases a with
  | stop g => exact g
  | _ => cases l

theorem checkFirst (b : Board) (x m : Nat) : check b x m 1=b.date x m+293 := rfl

theorem checkNext (b : Board) (x m i : Nat) : check b x m (i+1)=check b x m i+286 := by
  unfold check scan;omega

theorem westFirst (b : Board) (x m : Nat) : west b x m 0=check b x m m+17 := by
  unfold check west backTime scan;omega

theorem westNext (b : Board) (x m i : Nat) : west b x m (i+1)=west b x m i+1+857 := by
  unfold west backTime;omega

theorem Turn.next (a : Turn b x m k) : west b x m (quote x m)+1=b.date 0 (quote x m)+25 :=
  a.room.next a.zero

theorem Room.eastBound (a : Room b x m) (l : i≤m) : check b x m i+17≤b.alarm :=
  a.before l

theorem Room.westBound (a : Room b x m) (l : i≤quote x m) : west b x m i+1≤b.alarm :=
  a.after l

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Grid
