import Rule30.CompassDuetApart

/-!
At every common comparison, the entire suffix from coordinate
−18 to the right is independent of the high operands. Its two
possible words differ exactly at coordinate 3.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Duet
open Packet (evolve)
open Ruler (frame)
open Radix (Program)

def word (b : Bool) := if b then 0x64b0015 else 0x66b0015

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4000000 in
theorem sample (b : Bool) : evolve (seed b) 14337=word b := by
  cases b <;> decide +kernel

theorem period (q : Panel) (t k : Nat) {j : Int} (u : q.tap 2≤j) :
    q.stream (t+8*k) j=q.stream t j := by
  induction k with
  | zero => simp
  | succ k ih =>
    let a := t+8*k
    have x := q.cell a 2
    have y := q.cell (a+2^2) 2
    rw [show t+8*(k+1)=a+2^2+2^2 by unfold a;omega]
    by_cases h : q.tap 2=j
    · rw [←h,Bool.eq_not_of_ne y.1,Bool.eq_not_of_ne x.1,Bool.not_not]
      rw [h];exact ih
    rw [y.2 _ (by omega),x.2 _ (by omega)]
    exact ih

theorem aligned {p : Program} {x : Nat} (h : (upper p x).testBit 0=false) :
    ∃ d, Chime.phase (entry p (2*x))=7+8*d := by
  have e : entry p (2*x)=8*upper p x+6 := (Radix.select h).2
  refine ⟨upper p x+4*Chime.total (entry p (2*x)),?_⟩
  rw [Chime.phase]
  omega

theorem suffix {p : Program} {x : Nat} (h : (upper p x).testBit 0=false)
    (b : Bool) (i : Nat) :
    (device b).row (entry p (2*x)) (-18+i)=(word b).testBit i := by
  obtain ⟨d,e⟩ := aligned h
  rw [Chime.Panel.row,e,period (device b) 7 d (by rw [line];omega),
    Chime.Panel.fromSeed,spacing,←sample]
  exact (stripe b 14337 i).symm

theorem oneBit {p : Program} {x : Nat} (h : (upper p x).testBit 0=false)
    (b : Bool) (j : Int) (u : -18≤j) :
    Turn.flip ((device b).row (entry p (2*x))) 3 j=
      (device (!b)).row (entry p (2*x)) j := by
  let i := (j+18).toNat
  have e : j= -18+i := by unfold i;omega
  have a : (device b).row (entry p (2*x)) 3=(word b).testBit 21 := suffix h b 21
  rw [Turn.flip,e,suffix h,a,suffix h]
  by_cases v : i<27
  · have f : ∀ b : Bool, ∀ i : Fin 27,
        (if -18+(i.val:Int)=3 then !((word b).testBit 21) else (word b).testBit i.val)=
          (word (!b)).testBit i.val := by decide +kernel
    exact f b ⟨i,v⟩
  have g (t : Bool) : (word t).testBit i=false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (show word t<2^27 by cases t <;> decide) (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [if_neg (by omega),g,g]

end Rule30.Rotor.Front.Pair.Compass.Duet
