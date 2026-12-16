import Rule30.TrackChimeFrostFlightStencilFront

/-! Immediately before the first test, a gap of zeros
separates the chosen ray from a high strictly to its east.
Even the easternmost possible witness is west of the tip by two. -/
namespace Rule30.TrackChime.Frost.Flight.Stencil
open HiddenTile.Ivy.Fifo (Word)
open Online (At)
set_option Elab.async false
set_option maxHeartbeats 500000

def gap (i : Nat) := Odometer.first (ray spark (offset i) (unitAt i)) (4*unitAt i)

theorem witness (i : Nat) :
    ∃k,offset i+1+↑(k:Nat)≤(13:Int) ∧ ray spark (offset i) (unitAt i) k=true := by
  by_cases e : i=0
  · subst i
    exact ⟨0,by decide +kernel,by decide +kernel⟩
  let j := 3*i
  have g := Short.odd singleton j 1 (by decide)
  rw [show singleton.P=1 from rfl,Nat.one_mul,Nat.mul_one] at g
  have a := positive 0
  have l := Sieve.strict singleton (show 0<j by unfold j;omega)
  have v : singleton.tap j≤13 := by
    change 15-↑(singleton.distance j)≤(13:Int)
    omega
  have z : offset i<singleton.tap j := singleton.decrease j
  let k := (singleton.tap j-offset i-1).toNat
  have t : offset i+1+↑k=singleton.tap j := by unfold k;omega
  refine ⟨k,by omega,?_⟩
  rw [ray,t]
  have b := g.1
  change Ruler.frame spark (unitAt i) (singleton.tap j)=(spark (singleton.tap j) ^^ true) at b
  rw [b,edgeSpark.2 _ (by omega)];rfl

theorem nearest (i : Nat) :
    leads spark (offset i) (unitAt i) (gap i) ∧ offset i+1+↑(gap i)≤(13:Int) := by
  obtain ⟨k,e,v⟩ := witness i
  have l := (scale i).1
  have g := Odometer.first_spec (ray spark (offset i) (unitAt i)) (4*unitAt i)
  have u : gap i≤k := by
    by_cases z : k<gap i
    · have p := g.2.1 _ z
      rw [v,Odometer.blank] at p;contradiction
    omega
  refine ⟨⟨?_,g.2.1⟩,by omega⟩
  cases z : ray spark (offset i) (unitAt i) (gap i)
  · have r : gap i=4*unitAt i := g.2.2 z;omega
  rfl

theorem quiet (i t : Nat) (l : t≤gap i/2+1) : trace i t=false := by
  have := (nearest i).2
  exact (edgeSpark.after t).2 _ (by omega)

theorem distanceBound (i : Nat) :
    2*(gap i/2)+3≤singleton.distance (3*i+1) ∧ gap i/2<2*unitAt i := by
  have z := (nearest i).2
  have h := scale i
  have p : offset i=15-↑(singleton.distance (3*i+1)) := rfl
  omega

end Rule30.TrackChime.Frost.Flight.Stencil
