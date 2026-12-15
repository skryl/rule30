import Rule30.CompassQueueFast
import Rule30.TransitFilmEast

/-! Verify large powers of the right-moving map by solving the
columns in parallel. A successful check at width w certifies the
entire ray, including the infinite zero exterior. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Fast.Film
open Transit.Film (East)
open Watched.Control.Motion.Vault (Ray.walk Ray.hop_bit)
open Ruler (frame)

def grid (x w n : Nat) : East :=
  ⟨n,w+1,0,0,fun i => x.testBit (w-1-i)⟩

def Checks (x w n t y : Nat) :=
  x<2^w ∧ y<2^w ∧ t<2^n ∧ (grid x w n).table w=true ∧
  ∀ i : Fin w, ((grid x w n).col (w+1-i.val)).testBit t=y.testBit i.val

instance (x w n t y : Nat) : Decidable (Checks x w n t y) := by
  unfold Checks
  infer_instance

variable {x w n t y : Nat}

private theorem high (a : x<2^w) (t i : Nat) (l : w≤i) :
    (Ray.walk x t).testBit i=false := by
  induction t generalizing i with
  | zero => exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a
      (Nat.pow_le_pow_right (by decide) l))
  | succ t ih =>
    rw [Ray.walk,Ray.hop_bit,ih i l,ih _ (by omega),ih _ (by omega)]
    rfl

theorem verify (h : Checks x w n t y) : Ray.walk x t=y := by
  let e := grid x w n
  let r : Row := fun i => x.testBit i.toNat
  have f : Top r 0 x := by intro i;simp [r]
  have g : e.Fits r w := by
    constructor
    · intro i l u
      have b : e.col i=0 := by
        rcases show i=0 ∨ i=1 by omega with rfl|rfl <;> rfl
      rw [b,Nat.zero_testBit,show e.top=w+1 from rfl,
        show (↑(w+1:Nat):Int)-↑i=0+↑(w+1-i:Nat) by omega,f.run]
      exact high h.1 _ _ (by omega)
    · intro i l
      change x.testBit (↑(w+1:Nat)-↑(i+2:Nat):Int).toNat=x.testBit (w-1-i)
      congr 1
      omega
    exact h.2.2.2.1
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases l : i<w
  · have a := g.read t (w+1-i) (by omega)
    rw [show e.period=2^n from rfl,Nat.mod_eq_of_lt h.2.2.1,
      show e.top=w+1 from rfl,show (↑(w+1:Nat):Int)-↑(w+1-i:Nat)=0+↑i by omega,
      f.run] at a
    exact a.trans (h.2.2.2.2 ⟨i,l⟩)
  rw [high h.1 _ i (by omega),Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h.2.1
    (Nat.pow_le_pow_right (by decide) (by omega)))]

end Rule30.Rotor.Front.Pair.Compass.Queue.Fast.Film
