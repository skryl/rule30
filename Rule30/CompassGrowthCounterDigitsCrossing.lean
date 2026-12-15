import Rule30.CompassGrowthCounterDigitsWave

/-!
Any sufficiently low right-moving ray has a release opportunity.
A single change there produces a first hit at a known time. The
chosen bit stays inverted, and every higher ray stays unchanged,
at all subsequent times.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Digits
open Stop (detector)

def gap (n : Nat) (j : Int) := (Beacon.edge (n+1)-j).toNat
def slot (n : Nat) (j : Int) : Fin 11 := ⟨gap n j%11,Nat.mod_lt _ (by decide)⟩
def crossing (n : Nat) (j : Int) := gap n j-offset (slot n j)
def delay (n : Nat) (j : Int) := 26*n+18-stage (slot n j)
def alter (x : Row) (n : Nat) (j : Int) :=
  reversed (run x (crossing n j)) (j+↑(crossing n j))

theorem hit {n : Nat} {j : Int} (l : j+13≤Beacon.edge (n+1)) :
    j+↑(crossing n j)=Beacon.edge (n+1)-↑(offset (slot n j)) ∧
      (10+crossing n j)%11=stage (slot n j)+1 := by
  obtain ⟨a,b,c,d⟩ := alignment (slot n j)
  change _=gap n j%11 at d
  have h : (gap n j:Int)=Beacon.edge (n+1)-j := by unfold gap;omega
  unfold crossing
  omega

theorem diff (z : Row) (j : Int) : Rightmost (reversed z j) z j := by
  exact ⟨by simp [reversed,Growth.replace],fun i l => if_neg (by omega)⟩

theorem preserved (x : Row) (n : Nat) (j : Int) (t : Nat) :
    let d := crossing n j
    let y := alter x n j
    Ruler.frame y t (j+↑d)= !(Ruler.frame x (d+t) j) ∧
      ∀ i>j,Ruler.frame y t (i+↑d)=Ruler.frame x (d+t) i := by
  let d := crossing n j
  have a := (diff (run x d) (j+↑d)).after t
  dsimp only
  have h (i : Int) : Ruler.frame x (d+t) i=run (run x d) t (i+↑d+↑t) := by
    rw [Ruler.frame,run_add,Int.natCast_add,Int.add_assoc]
  rw [h]
  constructor
  · exact (show ∀ u v : Bool,u≠v → u=(!v) by decide) _ _ a.1
  intro i l
  rw [h]
  exact a.2 _ (by omega)

namespace Source
variable {x : Row} {n : Nat} {top : Int}

theorem quiet (u : Source x n top) : ¬detector.eventually x := by
  rintro ⟨t,h⟩
  exact (u.base t).quiet (by unfold Queue.Flare.gate;omega)
    (by unfold Queue.Flare.gate;omega) ((Stop.fires _).mp h)

theorem trigger (u : Source x (n+1) top) {j : Int} (l : j+13≤Beacon.edge (n+1)) :
    let y := alter x n j
    detector.fires (run y (delay n j)) ∧
      ∀ t<delay n j, ¬detector.fires (run y t) := by
  obtain ⟨a,b⟩ := hit l
  have f := u.base (crossing n j)
  rw [b] at f
  have g := inject (slot n j) f
  rw [←a] at g
  have c := (alignment (slot n j)).2.2.1
  have e := g.signal (by unfold Queue.Flare.flightTime;omega)
  rw [show Queue.Flare.flightTime n-stage (slot n j)=delay n j by
    unfold Queue.Flare.flightTime delay;omega] at e
  exact ⟨(Stop.fires _).mpr e.1,fun t h d => e.2 t h ((Stop.fires _).mp d)⟩

end Source
end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Digits
