import Rule30.CopperBellowsSlope

/-! Each late high spans at least seven disjoint doublings of physical Rule 30 time. This uses the exact time between parsed commands, without stopping the run to read it. -/
namespace Rule30.Copper.Bellows
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Track.Mirror (tape)

variable {x y j : Nat}

private theorem scaled (c d : Nat) {r A B : Nat} (e : 2^r*A≤B) :
    2^r*(c*(A-d))≤c*(B-d) := by
  rw [Nat.mul_left_comm,Nat.mul_sub_left_distrib]
  apply Nat.mul_le_mul_left
  have z : d≤2^r*d := Nat.le_mul_of_pos_left d (Nat.two_pow_pos _)
  omega

theorem expands (i k r : Nat)
    (g : 2^r*age i (iterateSource CTS.next (Scale.initial x y) i).tape ≤
      age k (iterateSource CTS.next (Scale.initial x y) k).tape) :
    2^r*time x y i≤time x y k :=
  scaled (Forte.rig x y).period (age 0 (tape x y)) g

theorem period (e : terminal x y j) : 2^40*time x y j≤time x y (j+40) := by
  apply expands
  unfold terminal at e
  rw [Code.plus,e]
  exact Nat.le_of_eq (periodBound _ _)

theorem long (e : terminal x y j) (i : Nat) (l : i<40) (h : High (Scale.initial x y) (j+i)) :
    2^growth i*time x y (j+i)≤time x y (j+i+1) := by
  unfold terminal at e
  rw [High,Code.plus,e] at h
  apply expands
  rw [Code.plus _ j i,Nat.add_assoc j i 1,Code.plus _ j (i+1),e]
  exact highBound _ _ _ l h

theorem ordered {i k : Nat} (d : i≤k) : time x y i≤time x y k := by
  rcases Nat.eq_or_lt_of_le d with rfl|h
  · exact Nat.le_refl _
  exact Nat.le_of_lt ((Forte.rig x y).earlier _ (Forte.liveAll x y k) h)

theorem positive (e : terminal x y j) : x≤y := by
  have q := Track.Latch.Script.correct Track.Mirror.program (Track.Mirror.start x y)
  exact (Track.Mirror.decides x y).mp (q.explicit.mp ⟨j,Track.Latch.sample Verse.P e⟩)

theorem cycle (e : terminal x y j) (i : Nat) : terminal x y (j+40*i) := by
  unfold terminal at *
  rw [Code.plus,e]
  exact Track.Latch.cycle Verse.P i

theorem highs (e : terminal x y j) (i : Nat) :
    High (Scale.initial x y) (j+i) ↔ i%40=0 ∨ i%40=10 ∨ i%40=20 ∨ i%40=34 := by
  unfold terminal at e
  rw [High,Code.plus,e]
  exact Track.Latch.high_iff Verse.P i

end Rule30.Copper.Bellows
