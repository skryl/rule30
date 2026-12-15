import Rule30.CompassGrowthCounterRaceSelectSim

/-!
The finite patch is indexed by one selector input and the two
usual binary amounts. It has the same period-143 left exterior
and blank right exterior as the plain comparison.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Select
open Stop (detector)
open Pulse (Word)

def start (x : Nat) := Race.start (scale x)

@[irreducible] def patch (x y : Nat) (b : Bool) :=
  List.ofFn fun i : Fin (firstSite (commands y)+1-start x).toNat => board x y b (start x+↑i.val)

def part : Word → List Bool
  | [] => []
  | b::w => patch (Growth.operands w).1 (Growth.operands w).2 b

def code : Encoding where
  left := Stop.exterior
  right := Watched.code.right
  start w := start (Growth.operands w.tail).1
  data := part

variable (x y : Nat) (b : Bool)

theorem outside (i : Int) (l : i<start x) : board x y b i=ether i := by
  have h : i<0 := by unfold start Race.start at l;omega
  rw [board,if_pos h]
  have f := Race.outside (scale x) y i l
  rwa [Race.seed,if_pos h] at f

theorem blank (j : Int) (h : firstSite (commands y)<j) : board x y b j=false := by
  rw [board,if_neg (by rw [pointAt] at h;omega),rail,Line.seed,if_neg (by omega),if_neg (by omega)]

theorem encoded : code.row (Rates.input x y b)=board x y b := by
  have a : Growth.operands (Growth.input x y)=(x,y) := by
    simp [Growth.operands,Growth.input,Pulse.parsed,Tally.digits_eq]
  have l : code.start (Rates.input x y b)=start x := by
    simp only [code,Rates.input,List.tail_cons,a]
  have m : code.data (Rates.input x y b)=patch x y b := by
    simp only [code,Rates.input,part,a]
  funext i
  rw [Encoding.row,l,m,show code.left=Stop.exterior by rfl,show code.right=Watched.code.right by rfl]
  split
  · rename_i h
    rw [Stop.exterior_read,outside _ _ _ _ h,ether]
    apply Queue.Flare.same
    unfold start Race.start at *
    omega
  dsimp only
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show start x+↑(i-start x).toNat=i by omega]
  rename_i h
  simp only [patch,List.length_ofFn] at h
  rw [blank _ _ _ _ (by omega)]
  simp [Watched.code,Period.read]

theorem launch : simulation.Rel (initial x y b) (code.row (Rates.input x y b)) := by
  rw [encoded]
  exact starts x y b

theorem correct : Halts (Two.step program) (Two.stopped program) (initial x y b) ↔
    detector.eventually (code.row (Rates.input x y b)) :=
  simulation.correct (launch x y b)

theorem parity : spin b y=(b ^^ decide (y%2=1)) := by
  induction y with
  | zero => simp [spin]
  | succ y ih =>
    rw [spin,ih]
    have g : decide ((y+1)%2=1)=(!decide (y%2=1)) := Stop.odd_succ _
    rw [g]
    cases b <;> cases decide (y%2=1) <;> decide

theorem behavior : detector.eventually (code.row (Rates.input x y b)) ↔
    y≤x ∧ b=decide (y%2=1) := by
  rw [encoded,verdict,parity]
  cases b <;> cases decide (y%2=1) <;> simp

theorem source : Halts (Two.step program) (Two.stopped program) (initial x y b) ↔
    y≤x ∧ b=decide (y%2=1) := (correct _ _ _).trans (behavior _ _ _)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Select
