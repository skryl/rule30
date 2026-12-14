import Rule30.CompassDuetFire

/-!
The ordinary six-command route starting from the last digit of
an even upper rank. The second route changes only the first two
intermediate rows.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Duet
open Radix (Program)
open Gray (index)

def baseAt (p : Program) (x : Nat) := 8*upper p x

theorem route {p : Program} {x : Nat} (h : (upper p x).testBit 0=false) :
    let a := baseAt p x
    let b := baseAt p (x+1)
    let c := baseAt p (x+2)
    Radix.moves 2 (a+2) (b+5) ∧ Radix.moves 2 (b+5) (b+6) ∧
      Radix.moves 2 (b+6) (b+7) ∧ Radix.moves 2 (b+7) c ∧
      Radix.moves 2 c (c+1) ∧ Radix.moves 2 (c+1) (c+2) := by
  have u (d : Nat) (v : d≤2) : tri p (3*x+d)=baseAt p x+d := by
    rw [triRank p x v,h,baseAt];simp
  have f (d : Nat) (v : d≤2) : tri p (3*(x+1)+d)=baseAt p (x+1)+(5+d) := by
    rw [triRank p (x+1) v,reverse,h,baseAt];simp [Nat.add_assoc]
  have g (d : Nat) (v : d≤2) : tri p (3*(x+2)+d)=baseAt p (x+2)+d := by
    rw [triRank p (x+2) v,reverse,reverse,h,baseAt];simp
  have a := nextTri p (3*x+2)
  have b := nextTri p (3*(x+1))
  have c := nextTri p (3*(x+1)+1)
  have d := nextTri p (3*(x+1)+2)
  have e := nextTri p (3*(x+2))
  have f0 := f 0 (by decide)
  have g0 := g 0 (by decide)
  simp only [Nat.add_zero] at f0 g0
  have z := nextTri p (3*(x+2)+1)
  rw [u 2 (by decide),show 3*x+2+1=3*(x+1)+0 by omega,f 0 (by decide)] at a
  rw [f 1 (by decide),f0] at b
  rw [Nat.add_assoc,f 1 (by decide),f 2 (by decide)] at c
  rw [f 2 (by decide),show 3*(x+1)+2+1=3*(x+2)+0 by omega,g 0 (by decide)] at d
  rw [g 1 (by decide),g0] at e
  rw [Nat.add_assoc,g 1 (by decide),g 2 (by decide)] at z
  exact ⟨a,b,c,d,e,z⟩

theorem even {n : Nat} (u : n%2=0) : 0=index n :=
  Radix.down (by rw [Nat.testBit_zero,u];rfl)

theorem odd {n : Nat} (u : n%2=1) : 0≠index n := by
  intro g
  have e := Sweep.zero g
  rw [Nat.testBit_zero,u] at e;contradiction

theorem second (x d : Nat) (u : d<8) : (8*x+d).testBit 2=decide (4≤d) := by
  rw [Nat.testBit_add_one,Nat.testBit_add_one,Nat.testBit_zero,Nat.div_div_eq_div_mul,
    show (8*x+d)/(2*2)=2*x+d/4 by omega]
  exact decide_eq_decide.mpr (by omega)

theorem nested {n v : Nat} (h : 0=index n) (g : Radix.moves 2 n (v+1))
    (u : n<v) : Radix.moves 2 (n+1) v := by
  obtain ⟨k,b,e⟩ := g
  have z : 0<k := by
    by_cases x : k=0
    · rw [x,Radix.finish h] at e;omega
    omega
  refine ⟨k,Radix.promote h b z,?_⟩
  rw [Radix.restore h z] at e
  exact Nat.succ.inj e

end Rule30.Rotor.Front.Pair.Compass.Duet
