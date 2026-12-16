import Rule30.QueueVetoSurfCone

/-! For arbitrary eastern tails, even infinite ones, the detector's
first hit or eternal silence is unchanged. By tick 216 the quiet
trajectory has entered a protected region of TideWatch. -/
namespace Rule30.QueueVeto.Surf
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Swell (answer due)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool (Guard guard neighborhood)
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch
  (Plan outside path flip word sensor switched good result First mark heard silence contact)
open Rule30.Penta.Match.Tide renaming Lane → TapeLane
open Rule30.TideKernel.Watch (tone mode)
open Swell (plan expected report)

def trim (x : Row) (d : Nat) : Row := fun k => if k<6+↑d then x k else false

theorem slice (x : Row) (d : Nat) :
    TapeLane (trim x d) (Center.Reverse.word x 6 d) := by
  intro k
  by_cases e : k<d
  · rw [trim,if_pos (by omega),Center.word_bit _ _ e]
  rw [trim,if_neg (by omega),Nat.testBit_lt_two_pow]
  exact Nat.lt_of_lt_of_le (Center.Reverse.short ..) (Nat.pow_le_pow_right (by decide) (by omega))

namespace Front

variable {a b : Bool} {x : Row} (h : Front a b x) (i j : Bool)
include h

theorem enters {z : Nat} (q : TapeLane x z) (g : expected a b i j=false) :
    mode 216 (word z (plan a b i j) 216)=true := by
  refine (Rule30.TideKernel.Watch.same ?_ 216).trans (Swell.enters a b i j g).2
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases l : k<36
  · have v := cone h (plan a b i j) 216 (6+↑k) (by omega)
    rw [h.tracked i j q 216 k] at v
    rw [v]
    exact congrArg (fun r => decide (k<36) && r) (Swell.tracked a b i j 216 k)
  rw [decide_eq_false l,Bool.false_and,Bool.false_and]

theorem steady {z : Nat} (q : TapeLane x z) (g : expected a b i j=false)
    (t : Nat) (l : 216≤t) : mode t (word z (plan a b i j) t)=true := by
  induction t with
  | zero => contradiction
  | succ t ih =>
    by_cases w : t+1=216
    · rw [w];exact h.enters i j q g
    have v := Rule30.TideKernel.Watch.advance (ih (by omega))
    have r : plan a b i j (t+1)=none := by
      unfold plan due
      repeat' first | split | rfl | omega
    rw [word,r]
    exact v

theorem quiet (g : expected a b i j=false) (t : Nat) :
    sensor x (plan a b i j) t=tone t := by
  by_cases e : t≤420
  · exact (h.agrees i j t e).trans (Swell.quiet a b i j g t)
  let d := 440+t
  have z : ∀k<6+(d:Int),x k=trim x d k := fun k l => (if_pos l).symm
  have f : Front a b (trim x d) := fun k l =>
    (z k (by unfold d;omega)).symm.trans (h k l)
  rw [sensor,cone z _ _ _ (by unfold d;omega)]
  exact (f.tracked i j (slice x d) t 0).trans
    (Rule30.TideKernel.Watch.read (f.steady i j (slice x d) g t (by omega)))

theorem truth : heard (sensor x (plan a b i j)) ↔ expected a b i j=true := by
  cases e : expected a b i j
  · exact iff_of_false (silence (h.quiet i j e)) (by decide)
  exact iff_of_true ⟨_,(h.first i j e).1⟩ rfl

end Front

theorem preserved (a b : Bool) (w : Word) : Front a b (row a b w) := west a b w

end Rule30.QueueVeto.Surf
