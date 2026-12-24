import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareRacePayload

/-! Two independently encoded unbounded inputs and one payload.
At the first physical encounter, one cell is the strict comparison.
That cell and its neighbour control a hold or complement operation
on the output of the immediately preceding Rule 30 write. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race

def input (a b : Nat) (p : Bool) :=
  beacon (prepared a) (arrivalB b) (payload (arrivalB b) p)

def tick (a b : Nat) := min (arrivalA a) (arrivalB b)

def generated (a : Nat) := firstWrite (prepared a) (arrivalA a)

theorem tails (a b : Nat) (p : Bool) (i : Int)
    (l : i<min (-10-2*(↑(age a):Int)) (site (arrivalB b)-1) ∨ -1<i) :
    input a b p i=false := by
  rw [input,unchanged _ _ _ _ (by unfold site at *;omega)]
  exact finite _ _ (by omega)

theorem starts (a b : Nat) (p : Bool) : armed (input a b p) :=
  atSource _ _ _ (initialized a)

theorem unlimited (a b : Nat) : 4*min a b≤tick a b := by
  have h := earlier b b (Nat.le_refl _)
  have g := unbounded a
  have f := unbounded b
  unfold tick
  omega

theorem encounter (a b : Nat) (p : Bool) : first (input a b p) (tick a b) := by
  unfold input tick
  by_cases l : a≤b
  · rw [Nat.min_eq_left (Nat.le_of_lt (earlier a b l))]
    exact ahead (preparedFirst a) (earlier a b l) _
  have h := later a b (by omega)
  rw [Nat.min_eq_right (Nat.le_of_lt h)]
  exact (behind (preparedFirst a) h _).1

theorem decision (a b : Nat) (p : Bool) :
    data (input a b p) (tick a b)=decide (b<a) ∧
      hold (input a b p) (tick a b)=decide (b<a) := by
  have h := encounter a b p
  have g := starts a b p
  by_cases l : a≤b
  · have k : tick a b=arrivalA a := Nat.min_eq_left (Nat.le_of_lt (earlier a b l))
    have f := (invert g h (by rw [k];exact phaseA a)).1
    rw [hold,f,decide_eq_false (by omega)]
    simp
  have e := later a b (by omega)
  have k : tick a b=arrivalB b := Nat.min_eq_right (Nat.le_of_lt e)
  have u : selector (input a b p) (tick a b)=true := by
    rw [k,input]
    exact (behind (preparedFirst a) e _).2
  have f := (retain g h (by rw [k];exact phaseB b) u).1
  rw [hold,u,f,decide_eq_true (by omega)]
  simp

theorem selection (a b : Nat) (p : Bool) :
    let x := input a b p
    let t := tick a b
    firstWrite x t=(if b<a then p else generated a) ∧
    secondWrite x t=(if b<a then p else !generated a) := by
  dsimp only
  have h := encounter a b p
  have g := starts a b p
  by_cases l : b<a
  · have e := later a b l
    rw [if_pos l,if_pos l,show tick a b=arrivalB b from Nat.min_eq_right (Nat.le_of_lt e)]
    exact deliver (initialized a) (preparedFirst a) e (phaseB b) p
  have e := earlier a b (by omega)
  have k : tick a b=arrivalA a := Nat.min_eq_left (Nat.le_of_lt e)
  have u := (invert g h (by rw [k];exact phaseA a)).2
  rw [u,if_neg l,if_neg l]
  have m : firstWrite (input a b p) (tick a b)=generated a := by
    have f := (ready g h _ (Nat.le_refl _)).1
    have v := (ready (initialized a) (preparedFirst a) _ (Nat.le_refl _)).1
    have j : gate (input a b p) (arrivalA a)=gate (prepared a) (arrivalA a) :=
      untouched _ _ _ _ e
    rw [sensors,sensors,Prod.mk.injEq] at j
    rw [firstWrite,write,generated,firstWrite,write,f,v,k,j.1,j.2]
  rw [m]
  exact ⟨rfl,rfl⟩

theorem comparisonWrite (a b : Nat) (p : Bool) :
    let x := input a b p
    let t := tick a b
    (∀i,i<t → secondWrite x i=(!firstWrite x i)) ∧
      (secondWrite x t=firstWrite x t ↔ b<a) := by
  dsimp only
  refine ⟨earlierWrite (starts a b p) (encounter a b p),?_⟩
  rw [(selection a b p).1,(selection a b p).2]
  by_cases h : b<a
  · simp [h]
  simp [h]

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race
