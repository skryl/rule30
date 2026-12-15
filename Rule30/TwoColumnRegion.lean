import Rule30.TwoColumnSheetWidth

/-! Bounds at the first exit from a region. A linear bound on
the outgoing operands keeps the time bound quadratic after any
fixed number of regions. -/
namespace Rule30.Two.Column.Path.Region
open Reach
open Ray (Table Label State)
open Route (swapped exchange)
variable {m : Nat} {p : Table m} {s : State m} {b h i t n : Nat}

theorem step_size (p : Table m) (s : State m) (g : covers s b) (n : Nat) :
    covers (stateAt p s n) (b+n) := by
  have a := Transfer.bound p s 0 n (Nat.zero_le _)
  have d := Transfer.bound (swapped p) (exchange s) 0 n (Nat.zero_le _)
  simp only [Route.swapped_run] at d
  simp only [exchange,Nat.add_zero] at d a
  change (stateAt p s n).x≤s.x+n at a
  change (stateAt p s n).y≤s.y+n at d
  exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by have := g.1;omega),
    by have := g.2;omega⟩

theorem raise (g : covers s b) (v : b≤n) : covers s n :=
  ⟨Nat.lt_of_lt_of_le g.1 v,Nat.lt_of_lt_of_le g.2 v⟩

theorem mirror (g : covers s b) : covers (exchange s) b := ⟨g.2,g.1⟩

theorem paired (a : First.atStep p s h) (v : covers s b) (u : Transfer.pair p) :
    Height.narrow p s h (2*b+25) := by
  intro t l
  apply Nat.lt_of_not_ge
  intro w
  have x := v.1
  have y := v.2
  obtain ⟨q,r,k,j,d,f⟩ := Transfer.rates a u l (by omega) (by omega)
  by_cases g : k=2 ∨ j=2
  · have := Transfer.contract d f a v l g
    omega
  have := d.values
  have := f.values
  rw [show k=1 by omega] at d
  rw [show j=1 by omega] at f
  have z := Transfer.ceiling d f a l
  unfold Transfer.mass at z
  omega

def reserve (m b : Nat) :=
  Blind.rangeX m b + (m+1)*(Blind.rangeX m b+(m+1)+1)

theorem blind (a : First.atStep p s h) (v : covers s b) (u : Blind.blind p) :
    covers (stateAt p s h) (reserve m b) := by
  obtain ⟨k,e,r,f⟩ := Blind.split p s h
  have c : covers (stateAt p s k) (Blind.rangeX m b+1) := by
    rcases r with rfl|⟨t,rfl,z⟩
    · exact raise v (by unfold Blind.rangeX;omega)
    have g := (Blind.ranges u a v e z (i:=t) (by omega)).1
    have y : (stateAt p s t).y<Blind.rangeX m b := by
      have := v.1
      unfold Blind.rangeX
      omega
    rw [Height.add]
    exact step_size p _ ⟨g,y⟩ 1
  have d := Blind.finish (Height.drop a e) (by
    intro i l
    rw [← Height.add]
    exact f _ (by omega) (by omega))
  have l := Nat.mul_le_mul_left (m+1) (show (stateAt p s k).x+(m+1)+1≤
    Blind.rangeX m b+(m+1)+1 by have := c.1;omega)
  have g := step_size p _ c (h-k)
  rw [← Height.add,Nat.add_sub_of_le e] at g
  exact raise g (by unfold reserve;omega)

end Rule30.Two.Column.Path.Region
