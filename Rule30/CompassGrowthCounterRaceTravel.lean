import Rule30.CompassGrowthCounterRaceSeries

/-!
Exact source counts for the added instructions. Passing into an
existing table preserves every subsequent label and both amounts.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Layer

theorem join {Q : Type} (f : Q → Q) (c : Q) (i j : Nat) :
    iterateSource f c (i+j)=iterateSource f (iterateSource f c i) j := by
  induction i generalizing c with
  | zero => rw [Nat.zero_add];rfl
  | succ i ih => rw [Nat.succ_add,iterateSource,iterateSource];exact ih _

variable {s u w : Nat} (d : Device s u w) (n : Nat)

abbrev runTable := iterateSource (Two.step (table d n))

theorem runTail (c : Two.Config d.Q) (i : Nat) :
    runTable d n (lift d n c) i=lift d n (iterateSource (Two.step d.table) c i) := by
  induction i generalizing c with
  | zero => rfl
  | succ i ih => rw [runTable,iterateSource,forward,iterateSource];exact ih _

theorem loop (x y : Nat) (h : x≤y) :
    runTable d n (first d n x y) (2*x)=first d n 0 (y-x) := by
  induction x generalizing y with
  | zero => rfl
  | succ x ih =>
    cases y with
    | zero => omega
    | succ y =>
      rw [show 2*(x+1)=2*x+1+1 by omega,runTable,iterateSource,iterateSource]
      rw [show y+1-(x+1)=y-x by omega]
      exact ih y (by omega)

theorem loadAll (y m : Nat) (h : m≤n) :
    runTable d n (filling d n 0 y) m=filling d n m y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [runTable,Stop.successor]
    exact (congrArg (Two.step (table d n)) (ih (by omega))).trans (up d n (by omega) _)

theorem travel (x y : Nat) (h : x≤y) :
    runTable d n (first d n x y) (2*x+1+n)=lift d n ⟨d.startLabel,n,y-x⟩ := by
  have q : runTable d n (first d n x y) (2*x+1)=filling d n 0 (y-x) := by
    rw [runTable,Stop.successor]
    exact congrArg (Two.step (table d n)) (loop d n x y h)
  rw [runTable,join]
  change runTable d n (runTable d n _ _) _=_
  rw [q,loadAll d n _ n (Nat.le_refl _),filling,select,dif_neg (by omega)]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Layer
