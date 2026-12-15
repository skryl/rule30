import Rule30.CompassGrowthCounterSealControl

/-!
The relation includes every pre-write visit, the downstream Y gate,
and both terminal outcomes. Every nonhalting step has positive
duration. Its full half-open time interval is silent.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal.Race
open Stop (detector)

def time (x y : Nat) := elapsed (initial machine (beginAt x y))

inductive On (x y : Nat) : State 2 → Row → Prop where
  | visit (j : Nat) (h : j≤mark x y) :
      On x y (atStep x y j) (run (launch x y).seed (time x y j))
  | finalY (h : y<x) :
      On x y (atStep x y (mark x y+1)) (run (launch x y).seed (stage x y).delay)
  | done (h : y<x) :
      On x y (atStep x y (mark x y+2)) (run (launch x y).seed (launch x y).delay)
  | trapped (h : x≤y) (t : Nat) :
      On x y (row 0 (y-x)) (run (launch x y).seed ((stage x y).delay+t))

def Rel (c : State 2) (z : Row) := ∃ x y, On x y c z

variable (x y : Nat)

theorem stamp : time x y (mark x y)+1=(stage x y).delay := (proper x y).delay.symm

theorem advance {c : State 2} {z : Row} (a : On x y c z) (g : ¬Two.stopped machine c) :
    ∃ d, 0<d ∧ On x y (Two.step machine c) (run z d) ∧
      ∀ t<d, ¬detector.fires (run z t) := by
  have b : (launch x y).delay=(stage x y).delay+1 := rfl
  cases a with
  | visit j l =>
    by_cases e : j=mark x y
    · subst j
      refine ⟨1,by decide,?_,?_⟩
      · rw [←successor,←run_add,stamp]
        by_cases h : y<x
        · exact .finalY h
        have d : x≤y := by omega
        rw [loop x y d]
        have w := On.trapped d 0
        rw [Nat.add_zero] at w
        exact w
      intro r hr
      rw [←run_add]
      exact (launch x y).safe (by have := stamp x y;omega)
    let u := state (initial machine (beginAt x y)) j
    obtain ⟨f,r⟩ := (installed machine (beginAt x y)).schedule j
    change time x y j+cost u=time x y (j+1) at r
    have m : j+1≤mark x y := by omega
    refine ⟨cost u,f,?_,?_⟩
    · rw [←successor,←run_add,r]
      exact .visit _ m
    intro t ht
    have d : time x y (j+1)+1≤(stage x y).delay := ((proper x y).interval m).1
    rw [←run_add]
    exact (launch x y).safe (by omega)
  | finalY l =>
    refine ⟨1,by decide,?_,?_⟩
    · rw [←successor,←run_add,←b]
      exact .done l
    intro t ht
    rw [←run_add]
    exact (launch x y).safe (by omega)
  | done l =>
    rw [(exit x y l).2] at g
    exact False.elim (g rfl)
  | trapped l t =>
    refine ⟨1,by decide,?_,?_⟩
    · rw [←run_add,Nat.add_assoc]
      exact On.trapped l (t+1)
    intro i _ v
    rw [←run_add] at v
    have f := (event x y).mp ⟨_,v⟩
    omega

theorem finish {c : State 2} {z : Row} (a : On x y c z) (g : Two.stopped machine c) :
    detector.eventually z := by
  cases a with
  | visit j l => exact False.elim (running x y l g)
  | finalY l => rw [(exit x y l).1] at g;cases g
  | done l =>
    exact ⟨Stop.alarm (launch x y).station,by rw [←run_add];exact (first x y l).1⟩
  | trapped _ _ => cases g

def simulation : Two.Realizes machine detector where
  Rel := Rel
  advance := by
    rintro _ _ ⟨a,b,h⟩ g
    obtain ⟨d,p,n,q⟩ := advance a b h g
    exact ⟨d,p,⟨a,b,n⟩,q⟩
  finish := by
    rintro _ _ ⟨a,b,h⟩ g
    exact finish a b h g

theorem prepared : simulation.Rel (beginAt x y) (code.row (Growth.input x y)) := by
  rw [built]
  have a := On.visit (x:=x) (y:=y) 0 (Nat.zero_le _)
  rw [show time x y 0=0 from rfl,run,show atStep x y 0=beginAt x y from rfl] at a
  exact ⟨x,y,a⟩

theorem correct :
    Halts (Two.step machine) (Two.stopped machine) (beginAt x y) ↔
      detector.eventually (code.row (Growth.input x y)) :=
  simulation.correct (prepared x y)

theorem compares :
    detector.eventually (code.row (Growth.input x y)) ↔ y<x := by
  rw [built,event]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal.Race
