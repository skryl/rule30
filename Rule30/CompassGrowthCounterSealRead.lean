import Rule30.CompassGrowthCounterSealAlarm

/-!
A fixed observation at the origin. The row is eventually blank on
the right, and only a bound large enough to include the rightmost
one is needed. A bounded square search recovers the original width.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal
open Clock (Crop)
open Ruler (frame)

def root (r : Nat) :=
  Odometer.first (fun a => decide (r<143*((a+1)*(a+1)))) r

def span (r : Nat) := 2*(r-143*(root r*root r)-root r)

theorem correction (a u : Nat) (h : u≤a) :
    span (143*(a*a)+a+u)=2*u := by
  have e : root (143*(a*a)+a+u)=a := by
    apply Tally.found (by omega)
    · rw [decide_eq_true_iff,Nat.add_mul,Nat.mul_add a a 1,Nat.one_mul,Nat.mul_one]
      omega
    intro j hj
    have b := Nat.mul_le_mul (show j+1≤a from hj) (show j+1≤a from hj)
    apply decide_eq_false
    omega
  rw [span,e]
  omega

def Last (z : Row) (r : Nat) := z (↑r)=true ∧ ∀ i>(↑r:Int), z i=false

theorem measured_right {s : Crop} {r : Nat} (h : Last s.data r) (l : r≤s.radius) :
    Clock.right s=r := by
  have f : Odometer.first (fun i => s.data (↑s.radius-↑i)) s.radius=s.radius-r := by
    apply Tally.found (by omega)
    · rw [show (s.radius:Int)-↑(s.radius-r:Nat)=↑r by omega];exact h.1
    intro j hj
    exact h.2 _ (by omega)
  rw [Clock.right,f];omega

def trace (s : Crop) := PhaseReader.atSite s.data (↑(Clock.right s))

namespace Board
variable (b : Board)

def pos (t : Nat) := 143*(b.key*b.key)+b.key+(b.start+t)

theorem position (t : Nat) : ↑(b.pos t)=b.offset+↑t := by
  have h := b.young
  have e : b.key+b.start=13+103*b.delay+b.depth := by unfold key;omega
  unfold pos offset edge target Queue.Flare.terminal Queue.Flare.gate station
  omega

theorem last (t : Nat) : Last (run b.seed t) (b.pos t) := by
  have a := b.top.after t
  constructor
  · rw [b.position]
    have h := b.preserved t 0 (by omega)
    rw [onRay,PhaseReader.atSite,Int.add_zero] at h
    exact h.trans a.1
  intro i hi
  rw [b.position] at hi
  have g := b.preserved t (i-(b.offset+↑t)) (by omega)
  rw [onRay,PhaseReader.atSite,show b.offset+↑t+(i-(b.offset+↑t))=i by omega] at g
  exact g.trans (a.2 _ (by omega))

theorem extent {t : Nat} (l : t≤b.delay) : span (b.pos t)=2*(b.start+t) := by
  apply correction
  have := b.young
  unfold key
  omega

theorem observed {s : Crop} {t : Nat} (a : s.data=run b.seed t)
    (l : b.pos t≤s.radius) (h : t≤b.delay) :
    span (Clock.right s)=2*(b.start+t) ∧
      ∀ i≥-↑b.depth, trace s i=frame b.x t i := by
  have e : Clock.right s=b.pos t := measured_right (by rw [a];exact b.last t) l
  refine ⟨by rw [e];exact b.extent h,?_⟩
  intro i hi
  rw [trace,e,a,b.position]
  exact b.preserved _ i hi

theorem bounded {t : Nat} (h : t≤b.delay) : b.pos t≤b.pos b.delay := by
  unfold pos;omega

end Board
end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal
