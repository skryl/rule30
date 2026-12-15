import Rule30.CompassGrowthCounterRaceRead

/-!
The raw Y test is the last input to the actual alarm. Every raw X
test has a second causal path. Toggling its last input gives a first
stationary hit exactly seven ticks later on either branch.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Queue.Flare (bit lit)
open Stop (detector)

variable {x y i : Nat}

theorem yAlarm (a : i≤x) (b : i≤y) (v : Bool) :
    detector.fires (step (Growth.replace (probeY x y i) 2 v)) ↔ v=false := by
  have f (j : Int) (l : -2≤j) (u : j≤0) :
      step (Growth.replace (probeY x y i) 2 v) j=bit (25+j) := by
    have e : step (Growth.replace (probeY x y i) 2 v) j=step (probeY x y i) j :=
      light_cone (t:=1) (x:=Growth.replace (probeY x y i) 2 v) (y:=probeY x y i)
        (fun k _ m => if_neg (by omega))
    rw [e]
    exact (frontX a b).wall _ (by omega) (by omega)
  rw [Stop.fires,lit,f _ (by decide) (by decide),f _ (by decide) (by decide),
    f _ (by decide) (by decide),show step (Growth.replace (probeY x y i) 2 v) 1=(!v)
      from (yGate a b).2 v]
  cases v <;> decide

def localRow (b : Bool) : Row := fun j => if b then cell 3 (14-j).toNat else bit (38+j)
def shifted (b : Bool) : Row := fun j =>
  if j<1 then ether j else run (reversed (localRow b) 4) 3 j

private theorem check (b : Bool) (s : Fin 5) :
    lit (run (shifted b) s.val) ↔ s.val=4 := by
  unfold lit
  decide +revert +kernel

theorem localX (a : i≤x) (b : i<y) (j : Int) (l : -2≤j) (u : j≤8) :
    probeX x y i j=localRow (decide (i=x)) j := by
  by_cases e : i=x
  · subst i
    rw [probeX,beneath b (by unfold change;omega) (by omega),localRow,
      decide_eq_true rfl,if_pos rfl]
    have v := trace x (t:=286*x+52) (d:=3) (by decide) (by unfold change;omega)
      (14-j).toNat (by omega)
    rwa [show (17:Int)-↑(3:Nat)-↑(14-j).toNat=j by omega] at v
  rw [probeX,above _ _ _ (by unfold right change;omega),before _ _ (by unfold head;omega),
    periodic,localRow,decide_eq_false e,if_neg (by decide)]
  apply Queue.Flare.same
  omega

theorem three (a : i≤x) (b : i<y) (j : Int) (l : -6≤j) (u : j≤5) :
    run (reversed (probeX x y i) 4) 3 j=shifted (decide (i=x)) j := by
  rw [shifted]
  split
  · rename_i g
    have f : run (reversed (probeX x y i) 4) 3 j=run (probeX x y i) 3 j :=
      light_cone (fun k _ m => if_neg (by omega))
    rw [f,probeX,←run_add,show 286*i+52+3=286*i+55 by omega]
    by_cases e : i=x
    · subst i
      rw [show 286*x+55=change x by rfl,beneath b (Nat.le_refl _) (by omega),
        (under x).1,stopRow,Growth.replace,if_neg (by omega)]
    exact (frontPay a b).wall _ (by omega) (by omega)
  rename_i g
  apply light_cone
  intro k e f
  simp only [reversed,Growth.replace,localX a b k (by omega) (by omega),
    localX a b 4 (by decide) (by decide)]

theorem later (a : i≤x) (b : i<y) {s : Nat} (l : s≤4) :
    lit (run (reversed (probeX x y i) 4) (3+s)) ↔ s=4 := by
  have f (j : Int) (g : -2≤j) (u : j≤1) :
      run (reversed (probeX x y i) 4) (3+s) j=run (shifted (decide (i=x))) s j := by
    rw [run_add]
    apply light_cone
    exact fun k _ _ => three a b k (by omega) (by omega)
  rw [lit,f _ (by decide) (by decide),f _ (by decide) (by decide),
    f _ (by decide) (by decide),f _ (by decide) (by decide)]
  exact check _ ⟨s,by omega⟩

theorem xAlarm (a : i≤x) (b : i<y) :
    let z := reversed (probeX x y i) 4
    detector.fires (run z 7) ∧ ∀ t<7,¬detector.fires (run z t) := by
  refine ⟨(Stop.fires _).mpr ((later a b (s:=4) (by decide)).mpr rfl),?_⟩
  intro t h
  rw [Stop.fires]
  by_cases l : 3≤t
  · rw [show t=3+(t-3) by omega,later a b (by omega)]
    omega
  have f (j : Int) (u : j≤1) :
      run (reversed (probeX x y i) 4) t j=run (probeX x y i) t j :=
    light_cone (fun k _ m => if_neg (by omega))
  rw [lit,f _ (by decide),f _ (by decide),f _ (by decide),f _ (by decide)]
  have g := safe (x:=x) (y:=y) (t:=286*i+52+t) (by unfold due;omega)
  rw [run_add,Stop.fires] at g
  exact g

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
