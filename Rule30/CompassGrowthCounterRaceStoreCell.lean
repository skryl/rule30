import Rule30.CompassGrowthCounterRaceStoreStage

/-!
At a refill, i counts successful debits so far and j counts
remaining stack cells from its top. The newest complete thirteenth
decrement is at age 296+286i. Its successors in the scan are
one block, or 143 ticks, older each. The second read locates the
previous contact's actual end mark.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store

def date (p m y i : Nat) := visit p (refill m y+13*i)
def age (i j : Nat) := 296+286*i+143*j
def put (p m y i j : Nat) := visit p (m+13*(y/13-i-j)-1)+1
def rim (prev : Option (Fin 13)) (r : Fin 13) (i j : Nat) :=
  match prev with
  | none => 443+286*i+143*j
  | some v => 11*(195*i+65+13*r.val-v.val)+2002*j-1

def bitAt (w : Row) (b : Int) (d : Nat) := old w b d 6

def valid (w : Row) (b : Int) (prev : Option (Fin 13)) (r : Fin 13) (i j : Nat) :=
  let v := bitAt w b (rim prev r i j)
  if prev.isSome then v else !v

def cell (w : Row) (b : Int) (prev : Option (Fin 13)) (r : Fin 13) (i j : Nat) :=
  bitAt w b (age i j) && valid w b prev r i j

variable {p s m y i j : Nat} {prev : Option (Fin 13)} {z : Row}

theorem recent (prev : Option (Fin 13)) (r : Fin 13) (i j : Nat) :
    age i j<rim prev r i j := by
  cases prev <;> dsimp [age,rim] <;> omega

theorem age_eq (a : alignment m) (p : Nat) (e : i+j≤y/13) :
    put p m y i j+age i j=date p m y i := by
  unfold put date visit refill age
  unfold alignment at a
  omega

theorem stored (a : Pass p s m y prev z) (e : i+j≤y/13) :
    run z (put p m y i j) 6=true := by
  unfold put
  have f := a.stage.room.2
  have g := a.stage.room.1
  unfold alignment at g
  rw [a.stage.zero (by unfold visit at *;omega) (by omega),decide_eq_true (by omega)]

theorem writeRead (a : Pass p s m y prev z) (e : i+j≤y/13) :
    bitAt (run z (date p m y i)) (edge p+↑(date p m y i)) (age i j)=true := by
  rw [bitAt,read a.high (age_eq a.stage.room.1 p e)]
  exact stored a e

theorem boundary (a : Pass p s m y prev z) (e : i+j≤y/13) :
    valid (run z (date p m y i)) (edge p+↑(date p m y i)) prev (phase y) i j=
      decide (i+j<y/13) := by
  cases prev with
  | none =>
    have q : m=2 := a.entry.2.1
    have u : meet p+143*(y/13-i-j)+rim none (phase y) i j=date p m y i := by
      dsimp [rim,date,visit,meet,refill];omega
    rw [valid,bitAt,read a.high u,initialBit a (by omega)]
    simp only [Option.isSome_none,Bool.false_eq_true,if_false]
    by_cases b : i+j<y/13
    · rw [decide_eq_true b,decide_eq_false (by omega)];rfl
    rw [decide_eq_false b,decide_eq_true (by omega)];rfl
  | some r =>
    obtain ⟨n,u,h,x⟩ := a.entry
    have f : visit p (n+182*(y/13-i-j))+1+rim (some r) (phase y) i j=date p m y i := by
      dsimp [rim,phase,date,visit,refill]
      omega
    rw [valid,bitAt,read a.high f]
    simp only [Option.isSome_some,if_true]
    by_cases b : i+j<y/13
    · rw [a.stage.zero (by unfold finish visit at *;omega) (by omega),
        decide_eq_true (by omega),decide_eq_true b]
    rw [show y/13-i-j=0 by omega,Nat.mul_zero,Nat.add_zero n,x,decide_eq_false b]

theorem stack (a : Pass p s m y prev z) (e : i+j≤y/13) :
    cell (run z (date p m y i)) (edge p+↑(date p m y i)) prev (phase y) i j=
      decide (j<y/13-i) := by
  rw [cell,writeRead a e,boundary a e,Bool.true_and,decide_eq_decide]
  omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store
