import Rule30.CompassGrowthCounterRaceMarch

/-!
The eastern end of every doubling transfer is an actual
Rule 30 read. A positive pair produces consecutive debit
bits 1,0. At the endpoint the first bit is 0. Replacing
that endpoint by 1 gives 1,1 and a delayed stationary alarm.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.March
open Stop (detector)
open Beacon (Marker press)

structure Ready (z : Row) (phase : Nat) : Prop where
  dark : ¬detector.eventually z
  anchor : ∀ t,t%11=phase → Marker (run z t) 0

variable {x y i q n u d : Nat} {z : Row}

theorem later (h : ¬detector.eventually z) (u : Nat) : ¬detector.eventually (run z u) := by
  rintro ⟨t,g⟩
  exact h ⟨_,by rw [run_add];exact g⟩

theorem Ready.shift (a : Ready z n) (h : (u+d)%11=n) :
    Ready (run z u) d := by
  refine ⟨later a.dark _,?_⟩
  intro t e
  rw [←run_add]
  exact a.anchor _ (by omega)

theorem firstWest (h : x<y) :
    Ready (run (physical x y) (testX x+286*(y-x))) 2 := by
  refine ⟨later (never h) _,?_⟩
  intro t e
  let k := 286*(y-x)+t-3
  have g := (armed (by omega : 3*x<3*y)).recurs (t:=k) (by unfold k;omega)
  rw [←run_add,show change (3*x)+k=testX x+286*(y-x)+t by unfold change testX k;omega] at g
  rw [←run_add]
  exact g

def pin (q i : Nat) : Int := 286*((i:Int)-↑q)+8

theorem endpoints (a : Marker z 0) : z 8=false ∧ z 9=false ∧ z 10=false :=
  ⟨a.one,a.two,a.three⟩

theorem pairs (a : Marker z 0) (l : i<q) :
    z (pin q i)=true ∧ z (pin q i+1)=false ∧ z (pin q i+2)=true := by
  have f (j : Int) (v : j≤2) : z (pin q i+j)=Queue.Flare.bit (124+j) := by
    rw [a.base _ (by unfold Beacon.edge Queue.Flare.gate pin;omega)]
    exact Queue.Flare.same (by unfold pin Beacon.edge Queue.Flare.gate;omega)
  rw [show z (pin q i)=_ by simpa using f 0 (by decide),f _ (by decide),f _ (by decide)]
  decide

theorem paidAgain (a : Marker z 0) (l : i<q) :
    step z (pin q i+1)=false := by
  have g := pairs a l
  rw [step,Int.add_sub_cancel,g.1,g.2.1,show pin q i+1+1=pin q i+2 by omega,g.2.2]
  rfl

theorem altered (a : Marker z 0) :
    z 8=false ∧ press z 0 8=true ∧ step (press z 0) 9=true ∧
    detector.fires (run (press z 0) 16) ∧ ∀ t<16,¬detector.fires (run (press z 0) t) := by
  refine ⟨a.one,rfl,?_,a.signal⟩
  rw [step,show (9:Int)-1=8 by decide,show (9:Int)+1=10 by decide]
  have g := endpoints a
  simp [press,Growth.replace,show Beacon.edge 0=8 from rfl,g,localRule]

theorem Ready.east (a : Ready z 0) (i : Nat) : Marker (run z (286*i)) 0 := a.anchor _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.March
