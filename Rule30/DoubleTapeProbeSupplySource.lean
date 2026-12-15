import Rule30.DoubleTapeProbeSupplyBlank

/-! A single row with a blank west and unmarked period-101 east.
The same orbit increments its unbounded odometer and executes
the local transfer at every depth, without staged supplies. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Supply
open Ruler
set_option Elab.async false

def base := duration 8
def stage (k : Nat) := time base k
def atStage (k : Nat) := visit zero base k
def span (k : Nat) := (-7-tap k).toNat/2

theorem source :
    (∀ j< -6, zero j=false) ∧ zero (-6)=true ∧
    (∀ j≥11, zero j=stock 0 (j-16) ∧ zero (j+101)=zero j) := by
  refine ⟨zero.edge.2,zero.edge.1,?_⟩
  intro j h
  rw [zero,clearEast,if_neg (by omega),clearEast,if_neg (by omega)]
  refine ⟨rfl,?_⟩
  rw [stock,stock]
  exact bit.same (by omega)

theorem driver : Driver zero base tap :=
  ⟨rays,fun k => zero.west _ (tap.bounds k).2⟩

theorem stage.ticks (k : Nat) : stage k=duration (radix k) := (radix.ticks _).symm

theorem stage.next (k : Nat) : stage (k+1)=stage k+stage k := time.next ..

theorem stage.positive (k : Nat) : 0<stage k := by
  rw [stage.ticks]
  have := radix.min k
  unfold duration
  omega

theorem stage.mono {i k : Nat} (le : i≤k) : stage i≤stage k := by
  induction k with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ k ih =>
    by_cases e : i=k+1
    · rw [e];exact Nat.le_refl _
    rw [stage.next]
    have := ih (by omega)
    omega

theorem atStage.handoff (k : Nat) :
    atStage k (tap k)=true ∧
    frame (atStage k) (stage k)=atStage (k+1) ∧
    (∀ i<k, atStage k (tap i)=false) ∧
    atStage (k+1) (tap (k+1))=true :=
  ⟨(driver.visit k).1,visit.next ..,(driver.visit k).2.2,(driver.visit _).1⟩

theorem count (a k : Nat) : read (frame zero (duration a)) k=a%radix k := by
  have h := load.live a 0
  refine Eq.trans (b:=read (load a 0) k) ?_ (h.read k)
  apply read.local (h.west _ (by omega)).symm (h.west _ (by omega)).symm
    (h.west _ (by omega)).symm
  intro i _
  exact (h.west _ (by have := (tap.bounds i).2;omega)).symm

theorem span.bounds (k : Nat) :
    tap k+2*span k< -6 ∧ -6≤tap k+2*(↑(span k)+1) ∧ span k<stage k := by
  have b := tap.bounds k
  rw [stage.ticks]
  unfold span
  unfold edge at b
  omega

theorem span.unbounded (n : Nat) : n≤span (2*n) := by
  have lo := rays.upper (2*n)
  have := (tap.bounds 0).2
  unfold span
  omega

/-- A return at any multiple of its own period restores the
source material above this tap. -/
theorem reset (k m : Nat) (j : Int) (gt : j>tap k) :
    frame zero (stage k*m) j=zero j := by
  have e := rays.right k 0 m gt
  rw [Nat.zero_add,Ruler.origin] at e
  exact e

theorem blankAt (k m : Nat) :
    Blank (frame zero (stage k*m)) (tap k) (span k) := by
  intro i l u
  rw [reset _ _ _ l]
  exact zero.edge.2 _ (by have := (span.bounds k).1;omega)

theorem delay (k m : Nat) :
    let z := frame zero (stage k*m)
    Quiet z (tap k) (span k) ∧ gate (frame z (span k)) (tap k)=true := by
  have b := blankAt k m
  refine ⟨blank.mp b,?_⟩
  dsimp only
  cases a : gate (frame (frame zero (stage k*m)) (span k)) (tap k)
  · have e : Quiet (frame zero (stage k*m)) (tap k) (span k+1) := by
      intro t l
      by_cases eq : t=span k
      · rwa [eq]
      exact blank.mp b t (by omega)
    have lo : tap k< -6 := by have := (tap.bounds k).2;omega
    have bad := (blank.mpr e) _ lo (by have := (span.bounds k).2.1;omega)
    rw [reset _ _ _ lo,zero.edge.1] at bad
    contradiction
  rfl

theorem atStage.pulse (k : Nat) :
    (∀ s≤span k, frame (atStage k) s (tap k)=true) ∧
    frame (atStage k) (span k+1) (tap k)=false := by
  have u := delay k 1
  rw [Nat.mul_one] at u
  change Quiet (atStage k) _ _ ∧ gate (frame (atStage k) _) _=true at u
  have on (s : Nat) (l : s≤span k) :=
    (u.1.hold _ l).trans (atStage.handoff k).1
  refine ⟨on,?_⟩
  rw [update,u.2,on _ (Nat.le_refl _)]
  rfl

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Supply
