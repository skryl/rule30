import Rule30.QueueVetoCross

/-! After changing the bit at tap j, a live rank i ≥ j and
any successful parse of the changed orbit cannot both be j and
cannot both be larger than j. Exactly one rank must be j. -/
namespace Rule30.QueueVeto.Compare
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Bobbin (rate socket program speed rpm)
open CyclicScan
set_option maxRecDepth 8192
namespace Board
variable (b : Board)
open Queue.Binary (bits)

theorem splitRank {c : Clock} {n m i j k : Nat} {u v : Word} {x : Row}
    (e : c.E+n=age i u) (h : Rightmost x (c.row n) (c.tap j))
    (p : parse c m x k v=true) (l : j≤i) :
    (i=j ∧ j<k) ∨ (j<i ∧ k=j) := by
  have a : c.tap j≤c.d := by unfold Clock.tap;omega
  have large : j≤k := by
    apply Nat.le_of_not_gt
    intro f
    have d : c.tap j≤c.tap (k+1) := by
      rcases Nat.eq_or_lt_of_le f with g|g
      · rw [←g];exact Int.le_refl _
      exact Int.le_of_lt (c.decreasing g)
    have z := (Coupler.Rank.shared e h p a (by unfold bits;omega : k+1≤bits c m k v)).mpr d
    have r : 2^(k+1)∣age i u :=
      Nat.dvd_trans (Nat.pow_dvd_pow 2 (show k+1≤i by omega)) (Queue.Binary.aligned ..)
    rw [Queue.Binary.digit,Nat.mod_eq_zero_of_dvd r] at z
    exact Nat.ne_of_gt (Nat.two_pow_pos k) z.symm
  have diff : age i u%2^(j+1)≠age k v%2^(j+1) :=
    fun q => Int.not_le.mpr (c.decreasing (show j<j+1 by omega))
      ((Coupler.Rank.shared e h p a (by unfold bits;omega)).mp q)
  rcases Nat.eq_or_lt_of_le l with f|f
  · left
    refine ⟨f.symm,Nat.lt_of_le_of_ne large ?_⟩
    intro r
    rw [←f,←r,Queue.Binary.digit,Queue.Binary.digit] at diff
    exact diff rfl
  right
  refine ⟨f,Nat.le_antisymm (Nat.le_of_not_gt ?_) large⟩
  intro q
  have x₁ : 2^(j+1)∣age i u :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 f) (Queue.Binary.aligned ..)
  have x₂ : 2^(j+1)∣age k v :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 q) (Queue.Binary.aligned ..)
  rw [Nat.mod_eq_zero_of_dvd x₁,Nat.mod_eq_zero_of_dvd x₂] at diff
  exact diff rfl

theorem later {w : Word} {i k m : Nat} {v : Word}
    (l : b.index<i) (h : live program w i)
    (r : b.visit≤commandAt w i)
    (p : parse (b.clock w) m (b.view b.veto (commandAt w i)) k v=true) :
    (i=b.index+1 ∧ b.index+1<k) ∨ (b.index+1<i ∧ k=b.index+1) := by
  have d := b.displaced _ _ r
  rw [projection,pin,←b.tap_eq w] at d
  exact splitRank (Queue.Binary.reaches (b.initialAge w) h).2.1 d p l

end Board
end Rule30.QueueVeto.Compare
