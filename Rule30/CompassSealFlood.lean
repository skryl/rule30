import Rule30.CompassSealClock

/-!
Control experiment for the single-row observation. One track of this
different automaton evolves by Rule 254, growing a solid interval.
The other track is stationary and periodic to the right. A fixed local
projection gives exactly Seal's two edge positions and its raw bit.
There is no Rule 30 evolution in the control experiment.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Seal.Flood
open Plan (Target)
open Pulse (Word)
open Center (Edge)
open Beam (Front)
open Clock (stripe)

def light (s : Nat) : Row := fun i => decide (left s 0≤i ∧ i≤right 0)

def grow (x : Row) : Nat → Row
  | 0 => x
  | t+1 => fun i => grow x t (i-1) || grow x t i || grow x t (i+1)

def paint (s : Nat) : Row := fun i => if i<6 then false else stripe s i

/-- Readout uses only the cell and its immediate right neighbor. -/
def project (a b : Row) : Row := fun i =>
  if a i then (a (i+1) || !(b i)) else b i

def image (s t : Nat) := project (grow (light s) t) (paint s)

theorem interval (s t : Nat) (i : Int) :
    grow (light s) t i=decide (left s t≤i ∧ i≤right t) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [grow,ih]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,decide_eq_true_eq,left,right]
    omega

theorem lit (s t : Nat) (i : Int) (l : left s t ≤ i) (r : i < right t) :
    image s t i=true := by
  rw [image,project,interval,interval,decide_eq_true (by omega),decide_eq_true (by omega)]
  rfl

theorem edge (s t : Nat) : Edge (image s t) (left s t) := by
  refine ⟨lit _ _ _ (Int.le_refl _) (by unfold left right;omega),fun i a => ?_⟩
  rw [image,project,interval,decide_eq_false (by omega)]
  change paint s i=false
  rw [paint,if_pos (by unfold left at a;omega)]

theorem exterior (s t : Nat) (i : Int) (r : right t<i) :
    image s t i=stripe s i := by
  rw [image,project,interval,decide_eq_false (by omega)]
  change paint s i=stripe s i
  rw [paint,if_neg (by unfold right at r;omega)]

theorem border (s t : Nat) : image s t (right t) = !(stripe s (right t)) := by
  rw [image,project,interval,interval,decide_eq_true (by unfold left right;omega),
    decide_eq_false (by omega),paint,if_neg (show ¬right t < 6 by unfold right;omega)]
  rfl

theorem front (s t : Nat) : Front (image s t) (right t) := by
  constructor
  · rw [Beam.copy,border,exterior _ _ _ (by omega),Clock.copied]
    cases stripe s (right t) <;> decide
  intro i h
  rw [Beam.copy,exterior _ _ _ h,exterior _ _ _ (by omega),Clock.copied]

theorem tails (s : Nat) :
    ∃ j : Int, 7≤j ∧ j<20 ∧ ∀ i : Int, 0≤i →
      light s (j+i)=false ∧ paint s (j+i)=stripe 0 i := by
  let j : Int := 7+(-7-32*(s:Int))%13
  refine ⟨j,by unfold j;omega,by unfold j;omega,fun i d => ?_⟩
  rw [light,paint,if_neg (by unfold j;omega)]
  constructor
  · rw [decide_eq_false (by unfold j right;omega)]
  unfold stripe HeadPilot.tail
  congr 2
  unfold j
  omega

end Rule30.Rotor.Front.Pair.Compass.Seal.Flood
