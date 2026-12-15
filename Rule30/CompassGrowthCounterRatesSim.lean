import Rule30.CompassGrowthCounterRatesWire

/-! Every ordinary source step is covered under one stationary detector. -/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates
open Stop (detector)

def Rel (s : State) (z : Row) := ∃ x y b t,
  s=state x y b t ∧ z=run (row x y b) t ∧ (stops s → t≤count x y)

def simulation : Two.Realizes machine detector where
  Rel := Rel
  finish := by
    rintro _ _ ⟨x,y,b,t,rfl,rfl,d⟩ g
    have a := d g
    have f : t≤209*count x y+26 := by omega
    exact ⟨209*count x y+26-t,by
      rw [←run_add,Nat.add_sub_of_le f]
      exact (deadline x y b ((outcome b x y).mp ⟨t,g⟩)).1⟩
  advance := by
    rintro _ _ ⟨x,y,b,t,rfl,rfl,_⟩ g
    refine ⟨1,by decide,?_,?_⟩
    · have u : state x y b (t+1)=Two.step machine (state x y b t) := Stop.successor _ _ _
      rw [←u,←run_add]
      exact ⟨x,y,b,t+1,rfl,rfl,fun e =>
        before x y b g ((outcome b x y).mp ⟨t+1,e⟩)⟩
    intro j hj r
    rw [←run_add] at r
    have d := before x y b g ((fires x y b).mp ⟨_,r⟩)
    exact (placed (script x y) b).safe (Nat.le_refl _) (by unfold count at d;omega :
      t+j≤(script x y).length) r

theorem begins (x y : Nat) (b : Bool) : simulation.Rel (initial x y b) (row x y b) :=
  ⟨x,y,b,0,rfl,rfl,fun _ => Nat.zero_le _⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates
