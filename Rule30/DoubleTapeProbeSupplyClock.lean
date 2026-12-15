import Rule30.DoubleTapeProbeSupplyZero

/-! Every opening of the unbounded odometer tests its own low
digits physically. A run of constant values on one ray is
equivalent to the low k bits being zero. The following tick
writes the exact next spaced return value of the same tap. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Supply
open Ruler
set_option Elab.async false

def clock (a : Nat) := frame zero (base*a)

theorem clock.age (a : Nat) : clock a=Counter.age (8*a) := by
  rw [clock,Counter.age,base,duration,duration,Nat.mul_assoc]

theorem clock.read (a k : Nat) : Counter.read (clock a) k=8*(a%2^k) := by
  rw [clock.age,Counter.age,count,radix,Nat.mul_mod_mul_left]

theorem clock.add (a i : Nat) : frame (clock a) (base*i)=clock (a+i) := by
  rw [clock,clock,←Ruler.add,Nat.mul_add]

theorem clock.sealed (a : Nat) : ∀ j> -8, clock a j=zero j := by
  intro j l
  have e := reset 0 a j (by have := (tap.bounds 0).2;omega)
  exact e

theorem clock.exact (a k : Nat) : Test (clock a) k ↔ a%2^k=0 := by
  constructor
  · intro q
    have e : ∀ j>tap k, clock a j=zero j := by
      have b := blank.mpr q
      intro j l
      by_cases u : j≤ -8
      · rw [b _ l (by have := (span.bounds k).2.1;omega),zero.edge.2 _ (by omega)]
      exact clock.sealed _ _ (by omega)
    have g : Counter.read (clock a) k=Counter.read zero k := by
      have b := (tap.bounds k).2
      exact read.local (e _ (by omega)) (e _ (by omega)) (e _ (by omega))
        (fun i l => e _ (rays.earlier l))
    have f := clock.read 0 k
    rw [clock,Nat.mul_zero,Ruler.origin,Nat.zero_mod] at f
    rw [clock.read,f] at g
    omega
  intro z
  obtain ⟨m,e⟩ := Nat.dvd_of_mod_eq_zero z
  rw [e,clock,←Nat.mul_assoc]
  exact (delay k m).1

theorem clock.test (a k : Nat) :
    (∀ s≤span k, frame (clock a) s (tap k)=clock a (tap k)) ↔ a%2^k=0 := by
  rw [←Test.hold,clock.exact]

theorem clock.zero {a k : Nat} (lt : a<2^k) : Test (clock a) k ↔ a=0 := by
  rw [clock.exact,Nat.mod_eq_of_lt lt]

theorem clock.active {a k : Nat} (hi : a%2^k≠0) :
    ∃ s<span k, frame (clock a) (s+1) (tap k)= !frame (clock a) s (tap k) := by
  apply Classical.byContradiction
  intro bad
  apply hi
  apply (clock.exact ..).mp
  intro s l
  cases e : gate (frame (clock a) s) (tap k)
  · rfl
  exact False.elim (bad ⟨s,l,by rw [update,e,Bool.xor_true]⟩)

theorem clock.write (a k : Nat) (q : Test (clock a) k) :
    let j := tap k
    clock a j=decide (a/2^k%2=1) ∧
    (∀ s≤span k, frame (clock a) s j=clock a j) ∧
    frame (clock a) (span k+1) j= !clock a j ∧
    frame (clock a) (span k+1) j=clock (a+2^k) j := by
  obtain ⟨m,e⟩ := Nat.dvd_of_mod_eq_zero ((clock.exact ..).mp q)
  have t : gate (frame (clock a) (span k)) (tap k)=true := by
    rw [e,clock,←Nat.mul_assoc]
    exact (delay k m).2
  have z : frame (clock a) (span k+1) (tap k)= !clock a (tap k) := by
    rw [update,t,Bool.xor_true,Test.hold.mp q _ (Nat.le_refl _)]
  refine ⟨?_,Test.hold.mp q,z,?_⟩
  · rw [clock.age,e,←Nat.mul_assoc,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
      show 8*2^k=radix k from rfl,←Nat.zero_add (radix k*m),parity,
      Counter.age,show duration 0=0 from rfl,Ruler.origin,zero.west _ (tap.bounds _).2,
      Bool.false_xor]
  dsimp only
  rw [z,clock,clock,Nat.mul_add]
  exact (rays.flip k (base*a)).symm

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Supply
