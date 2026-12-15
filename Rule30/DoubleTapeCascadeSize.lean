import Rule30.DoubleTapeCascadeSwitch

/-! The shortest nonempty base-four encoding suffices. Its body has
logarithmic length in the operand. A polynomial bound on the geometric
stride gives an explicit space and time cost in the numeric input. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade
open Ruler

def width (b : Nat) := b.log2/2+1

theorem width.fits (b : Nat) : b<4^width b := by
  rw [show 4=2^2 by decide,←Nat.pow_mul]
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (by unfold width;omega))

theorem width.minimal (b k : Nat) (pos : 0<k) (fits : b<4^k) : width b≤k := by
  by_cases zero : b=0
  · subst b
    simp [width,Nat.log2_zero]
    exact pos
  rw [show 4=2^2 by decide,←Nat.pow_mul,←Nat.log2_lt zero] at fits
  unfold width
  omega

private theorem power (b : Nat) : 2^b.log2≤max b 1 := by
  by_cases zero : b=0
  · subst b;rw [Nat.log2_zero];decide
  exact Nat.le_trans (Nat.log2_self_le zero) (Nat.le_max_left _ _)

theorem scale.bound (b : Nat) : scale (width b)≤128*(max b 1)^6 := by
  have upper := Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left (power b) 6)
  refine Nat.le_trans ?_ upper
  rw [width,scale,Nat.mul_assoc,show 4=2^2 by decide,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem period.bound (b : Nat) : period (width b)≤258560*(max b 1)^6 := by
  have e := Nat.mul_le_mul_left 2020 (scale.bound b)
  rw [←Nat.mul_assoc] at e
  exact e

def auto (w l n b : Nat) := machine w l n (digits b (width b))

theorem readLast (x : Row) (o : Int) (t k : Nat) :
    last (frame (shift (Rule30.run x t) (o+t)) 1) 200 k=
      Rule30.run x (t+1+8*k) (o+t+201-8*k) := by
  rw [last,←add,move,shift,frame,←run_add,Nat.add_assoc,
    show (200:Int)-16*k+(o+t)+↑(1+8*k:Nat)=o+t+201-8*k by omega]

theorem readTrigger (x : Row) (o : Int) (t : Nat) :
    frame (shift (Rule30.run x t) (o+t)) 1 200=
      Rule30.run x (t+1) (o+t+201) := by
  rw [move,shift,frame,←run_add,show (200:Int)+(o+t)+↑(1:Nat)=o+t+201 by omega]

/-- A single cell in absolute coordinates tests joint zero. No
reconstruction of the operand or its carry sequence enters the test. -/
theorem detector (w l n b m : Nat) (room : l≤w) (le : m≤n) :
    let k := width b
    let o := offset k w
    let t := period k*m
    let x := auto w l n b
    Rule30.run x t 200=decide (l+m≠0) ∧
    Rule30.run x (t+1) (o+t+201)=decide (m=n) ∧
    Rule30.run x (t+1+8*k) (o+t+201-8*k)=decide (m=n ∧ b=0) := by
  obtain ⟨_,left,trigger,_,_,both,_⟩ :=
    machine.run w l n b (width b) room (width.fits b) m le
  rw [readTrigger] at trigger
  rw [readLast] at both
  exact ⟨left,trigger,both⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade
