import Rule30.GridRevisitMajorityHigherShiftStoreConverge

/-!
A genuine three-bit binary counter in every marked continuation.
In phase zero the signs of all three updates are determined.
The first two cells supply an ordinary AND to the third.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Chart
open Transit.Wake
open Carrier (ray Agree)
set_option maxHeartbeats 1300000
set_option Elab.async false

structure Adds (y : Row) : Prop where
  low : ray y 4 30=(!y 30)
  middle : ray y 4 118=(y 118 ^^ y 30)
  high : ray y 4 214124=(y 214124 ^^ (y 30 && y 118))

variable {x y : Row} {s t : Nat}

theorem Adds.copy (h : Adds y) (g : Agree 214124 x y) : Adds x := by
  constructor
  · rw [g.after 4 _ (by decide),g _ (by decide),h.low]
  · rw [g.after 4 _ (by decide),g _ (by decide),g _ (by decide),h.middle]
  rw [g.after 4 _ (by decide),g _ (by decide),g _ (by decide),g _ (by decide),h.high]

theorem state (q : Nat) :
    let y := ray sample (4*q)
    y 30=(q%8).testBit 0 ∧ y 118=(q%8).testBit 1 ∧ y 214124=(q%8).testBit 2 := by
  have f := bits ⟨q%8,by omega⟩
  dsimp only at f ⊢
  rw [bit,bit,bit] at f
  have h : Closed sample (32*(q/8)) 214124 := thirdRail.double.multiple (q/8)
  rw [show 4*q=4*(q%8)+32*(q/8) by omega,h.repeat _ _ (by decide),
    h.repeat _ _ (by decide),h.repeat _ _ (by decide)]
  exact f

theorem count (q : Nat) : Adds (ray sample (4*q)) := by
  have a := state q
  have c := state (q+1)
  dsimp only at a c
  rw [Nat.mul_succ,Carrier.add] at c
  have h : ∀j : Fin 8,
      ((j.val+1)%8).testBit 0=(!j.val.testBit 0) ∧
      ((j.val+1)%8).testBit 1=(j.val.testBit 1 ^^ j.val.testBit 0) ∧
      ((j.val+1)%8).testBit 2=(j.val.testBit 2 ^^ (j.val.testBit 0 && j.val.testBit 1)) := by
    decide
  have g := h ⟨q%8,by omega⟩
  dsimp only at g
  rw [show (q%8+1)%8=(q+1)%8 by omega] at g
  constructor
  · rw [a.1,c.1,g.1]
  · rw [a.1,a.2.1,c.2.1,g.2.1]
  rw [a.1,a.2.1,a.2.2,c.2.2,g.2.2]

theorem increment (h : Mark x s) (l : 16*214124≤t) (d : 4∣s+t) :
    Adds (ray x t) := by
  obtain ⟨q,e⟩ := settled h l
  obtain ⟨m,g⟩ := d
  rw [g,←Nat.mul_add] at e
  exact (count _).copy e

theorem forever {v : Arithmetic.Tape} {b : Bool} {n : Nat}
    (h : Written y n 2 v b) (e : 4∣n+7) (q : Nat) :
    Adds (ray y (4*q)) := by
  obtain ⟨r,l,a⟩ := h.align
  rw [addresses.2.2] at a
  apply Adds.copy _ (a.after (4*q))
  rw [←Carrier.add]
  apply increment seed.mark
  · have f : 16*214124≤wait (clock 2) := by decide +kernel
    omega
  obtain ⟨m,g⟩ := e
  exact ⟨m+r+q,by omega⟩

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Chart
