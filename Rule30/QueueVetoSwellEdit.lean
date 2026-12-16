import Rule30.QueueVetoSwellClock

/-! The ordinary path uses no edits. A diagnostic path may toggle
the first generated head at tick 17 and the second at its
recomputed date, always at a single site on one tick. -/
namespace Rule30.QueueVeto.Swell
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool (Guard guard neighborhood)
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch
  (Plan outside path flip word sensor switched good result First mark heard silence contact)
open Rule30.Penta.Match.Tide renaming Lane → TapeLane
open Rule30.TideKernel.Watch (tone mode)

def plan (a _b i j : Bool) : Plan := fun t =>
  if t=17 ∧ i then some 47 else
  if t=1+due (a ^^ i) ∧ j then some (30+due (a ^^ i)) else none

def movie (a b i j : Bool) := path (row a b) (plan a b i j)
def column (a b i j : Bool) := sensor (row a b) (plan a b i j)
def packed (a b i j : Bool) := word (data a b) (plan a b i j)
def expected (a b i j : Bool) := answer (a ^^ i) (b ^^ j)

variable (a b i j : Bool)

theorem far (n k : Nat) (h : plan a b i j n=some k) : 36≤k := by
  unfold plan at h
  split at h
  · cases h;decide
  split at h
  · cases h;unfold due;split
    all_goals decide
  contradiction

theorem remote : outside (plan a b i j) :=
  fun n k h => Nat.le_trans (by decide) (far _ _ _ _ n k h)

theorem inactive (n : Nat) : plan a b false false n=none := by simp [plan]

theorem plain (n : Nat) : movie a b false false n=run (row a b) n :=
  Tidepool.Watch.natural _ _ (inactive a b) _

theorem ordinary : column a b false false=fun n => run (row a b) n 6 := by
  funext n
  exact congrFun (plain a b n) 6

theorem safe (t : Nat) :
    Guard (fun k => (data a b).testBit (k.toNat+2)) t (movie a b i j t) := by
  unfold movie
  induction t with
  | zero => exact guard _
  | succ t ih =>
    rw [path]
    cases e : plan a b i j (t+1) with
    | none => exact ih.advance 1
    | some k =>
      have l := far a b i j _ _ e
      exact (ih.advance 1).toggle (a:=6+↑k) (by omega)

theorem tracked (t : Nat) :
    TapeLane (movie a b i j t) (packed a b i j t) := by
  unfold movie packed
  induction t with
  | zero => exact start a b
  | succ t ih =>
    rw [path,word]
    apply switched
    have q := ih.forward
    have l := (safe a b i j t).quiet 0 5 (.inl (by decide))
    change path (row a b) (plan a b i j) t 5=run (row a b) t 5 at l
    have v : ∀r : Fin 11,((Tidepool.low r.val).testBit 5).toNat=
        (if r.val=0 ∨ r.val=9 then 0 else 1) := by decide
    have s : (Tidepool.drive t).toNat=Rule30.TideKernel.Cursor.drive t := v ⟨t%11,by omega⟩
    rw [l,neighborhood (known a b),s] at q
    exact q

theorem output (t : Nat) : column a b i j t=(packed a b i j t).testBit 0 :=
  tracked a b i j t 0

end Rule30.QueueVeto.Swell
