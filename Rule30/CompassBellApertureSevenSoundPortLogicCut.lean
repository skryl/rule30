import Rule30.CompassBellApertureSevenSoundPortDuo
import Rule30.CompassQueueBinaryPath
import Rule30.CompassQueueBinaryEdge

/-! Testing the actual moving tap of a binary Queue.
A finite upper-ray calculation can certify a gap between taps
after an edit, ruling out every parse at every address. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.BinaryCut
open Rotor.Front.Pair.Compass
open Queue Tower.Sentry
open Tower.Sentry renaming flip → flipCell
open Fast (Clock)
open Watched.Control.Motion.Vault (Ray.walk)

variable {c : Clock} {x y : Row} {z u v m t r i p j k : Nat} {a : Int}

/-- At any empty launch the following rank distinguishes every
zero-headed tape at the same address, irrespective of its suffix. -/
theorem delimiter (e : c.E+u=Binary.age k []) (w : Pulse.Word) :
    let n := u+2^(k+1)*(1+2*Binary.body w)
    c.E+n=Binary.age k (false::w) ∧ Rightmost (c.row n) (c.row u) (c.tap (k+1)) := by
  dsimp only
  constructor
  · rw [←Nat.add_assoc,e,Binary.age,Binary.age,Nat.pow_succ,Nat.mul_assoc,←Nat.mul_add,
      Binary.body,Binary.body]
    congr 1
    simp [Bool.toNat]
    omega
  refine ⟨?_,c.periodic _ _ _⟩
  rw [c.stride,decide_eq_true (by omega),Bool.xor_true]
  simp

def altered (c : Clock) (t k : Nat) :=
  flipCell (Ruler.frame c.x t) (c.tap (k+1))

theorem same :
    altered c t k=Canal.Fork.viewed c (k+1) t 0 := by
  funext s
  simp [altered,Canal.Fork.viewed,Canal.Fork.cut,flipCell,Tower.trial,Ruler.frame,run]

private theorem highest (e : Fast.Top x a (u ^^^ 1)) (f : Fast.Top y a u) :
    Rightmost x y a := by
  constructor
  · have g := e 0
    have h := f 0
    rw [Nat.testBit_xor,Int.natCast_zero,Int.add_zero] at g
    rw [Int.natCast_zero,Int.add_zero] at h
    rw [g,h]
    cases u.testBit 0 <;> decide
  intro s l
  obtain ⟨j,rfl⟩ : ∃j : Nat,s=a+↑j := ⟨(s-a).toNat,by omega⟩
  rw [e,f,Nat.testBit_xor,show (1:Nat).testBit j=false from
    Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt (by omega : 1≤j) Nat.lt_two_pow_self),
    Bool.xor_false]

structure Gap where
  rank : Nat
  age : Nat
  high : Nat
  point : Nat
  low : Nat

def test (z p j i : Nat) := Ray.walk (z >>> i) (p*2^j)=(z >>> i) ^^^ 1

def Check (z p e m k t i : Nat) (g : Gap) :=
  test z p (k+1) i ∧
  test z p g.rank g.high ∧ test z p (g.rank+1) g.low ∧
  g.low<g.point ∧ g.point<g.high ∧
  (Ray.walk z t ^^^ 2^i) >>> g.point=(Ray.walk z (p*g.age) >>> g.point) ^^^ 1 ∧
  2^k ∣ e+g.age ∧ 2^3≤e ∧ g.rank<k+(3+k*(m-1)+3)

instance (g : Gap) : Decidable (Check z p u m k t i g) := by
  unfold Check test
  infer_instance

def Rejected (c : Clock) (m t k : Nat) :=
  ∀j w,Binary.parse c m (altered c t k) j w=false

theorem reject (h : Fast.Top c.x 1 z) (g : Gap)
    (q : Check z c.P c.E m k t i g) :
    c.tap (k+1)=1+↑i ∧ Rejected c m t k := by
  obtain ⟨a,b,d,l,s,f,n,o3,u⟩ := q
  have o := c.locate (h.higher i) (k+1) a
  have e : Fast.Top (altered c t k) 1 (Ray.walk z t ^^^ 2^i) := by
    rw [altered,o]
    exact Canal.Fork.switch (h.run t) _
  have v := e.higher g.point
  rw [f] at v
  have j : Binary.Broken c (altered c t k) g.age g.rank (1+↑g.point) := by
    refine ⟨highest v ((h.run _).higher _),?_,?_⟩
    · rw [c.locate (h.higher g.low) (g.rank+1) d]; omega
    rw [c.locate (h.higher g.high) g.rank b]; omega
  have b3 : 3≤c.E.log2 := (Nat.le_log2 (by omega)).mpr o3
  have lu : g.rank<k+(Binary.capacity c m k+3) := by unfold Binary.capacity; omega
  exact ⟨o,fun r w => Bool.eq_false_iff.mpr (Binary.reject j n lu r w)⟩

theorem seen (h : Fast.Top c.x 1 z) (q : c.tap (k+1)=1+↑i) :
    run c.x t (c.tap (k+1)+↑t)=(Ray.walk z t).testBit i := by
  rw [q]
  exact h.run t i

end Rule30.Watched.Control.Seven.Edge.Sound.Port.BinaryCut
