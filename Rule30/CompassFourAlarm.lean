import Rule30.CompassFourWallGuard

/-!
One fixed stationary test of the initial unbounded counter.
Zero is silent forever. On positive inputs with low bits zero
the first violation has a delay determined by the two-adic
valuation alone. All delays occur while the controller continues
to advance the very same growing register.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four.Counter.Wall
open Ruler

def reports (z : Row) := ∃ t, alarm (run z t)

def First (z : Row) (t : Nat) :=
  alarm (run z t) ∧ ∀ u<t, valid (run z u)

def lag (i : Nat) := (-ray i).toNat

theorem lag.bounds (i : Nat) :
    i<lag i ∧ lag i≤limit i+1 ∧ lag i<lag (i+1) := by
  have f := fresh i
  have exactLag (j : Nat) : (lag j:Int)= -ray j := by
    have a := (fresh j).2.1
    exact Int.toNat_of_nonneg (by omega)
  have a := exactLag i
  have b := exactLag (i+1)
  omega

theorem lag.arrive (i : Nat) : ray i+↑(lag i)=0 := by
  have f := fresh i
  unfold lag
  omega

/-- The first alarm is a real change of the raw cell at physical
site zero. The six cells to its right still match the zero run. -/
theorem group.first (i m : Nat) :
    let z := group (2^i*(2*m+1))
    First z (lag i) ∧ Rightmost (run z (lag i)) (run Wall.base (lag i)) 0 := by
  have e := group.edge i m
  have a := e.after (lag i)
  rw [lag.arrive] at a
  refine ⟨⟨crossing a (silent _),?_⟩,a⟩
  intro t ht
  have s := lag.arrive i
  exact before (e.after t) (by omega) (silent t)

/-- If the low register already differs from its initial value,
the same stationary test reports at tick zero. -/
theorem immediate (p : Registers) (h : p.raw≠start) : First (build p) 0 := by
  refine ⟨fun g => h (valid.start g (build.ready p)),?_⟩
  intro u hu
  omega

theorem positive (p : Registers) (h : 0<rank p) : ∃ t, First (build p) t := by
  by_cases e : p.raw=start
  · have k := splitRank p
    rw [e,show phase start=0 by decide,Nat.add_zero] at k
    obtain ⟨i,m,b⟩ := decompose (p.high/2) (by omega)
    rw [build,k,b]
    exact ⟨_,(group.first i m).1⟩
  exact ⟨_,immediate p e⟩

theorem detects (p : Registers) : reports (build p) ↔ 0<rank p := by
  constructor
  · rintro ⟨t,a⟩
    apply Nat.lt_of_not_ge
    intro h
    rw [build,show rank p=0 by omega,snap,Nat.mul_zero,origin] at a
    exact a (silent t)
  intro h
  obtain ⟨t,a⟩ := positive p h
  exact ⟨t,a.1⟩

/-- No phase, time input or deadline is supplied to the test. -/
theorem nonzero (y : Nat) : reports (build (input 1 y)) ↔ 0<y := by
  rw [detects]
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro a
    rw [show y=0 by omega,show rank (input 1 0)=0 by decide] at h
    omega
  intro h
  apply Nat.lt_of_not_ge
  intro a
  have e : input 1 y=input 1 0 := rank.inj (by rw [show rank (input 1 0)=0 by decide];omega)
  have u := (input.exact 1 y).2
  rw [e,show (input 1 0).y=0 by decide] at u
  omega

/-- First reports range over unbounded times even when all initial
nonnegative rays and all future controller states are identical. -/
theorem unbounded (n : Nat) :
    let z := group (2^n)
    n<lag n ∧ First z (lag n) ∧ ¬reports base ∧
      ∀ t j, 0≤j → frame z t j=frame base t j := by
  have a := group.first n 0
  simp only [Nat.mul_zero,Nat.zero_add,Nat.mul_one] at a
  refine ⟨(lag.bounds n).1,a.1,?_,?_⟩
  · rintro ⟨t,g⟩
    exact g (silent t)
  intro t
  apply same
  intro j hj
  have e := (group.persistence (2^n) j.toNat).trans (ready j.toNat).symm
  rwa [Int.toNat_of_nonneg hj] at e

/-- Every 8192-tick return gives a new instance, with the
observer translated to that return's position. These are
different physical observation sites on the same orbit. -/
theorem revisit (n m : Nat) :
    reports (frame (group n) (8192*m)) ↔ 0<n+m := by
  rw [group.add,group.input,nonzero]
  omega

end Rule30.Rotor.Front.Pair.Compass.Four.Counter.Wall
