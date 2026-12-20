import Rule30.TrackSpoolSpindleReelRankSection

/-!
A mask and fixed grid for the entire second high substitution,
including its read epoch. Earlier low turns use the same initial row.
-/
namespace Rule30.TrackSpool.Spindle.Reel.Rank
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
open Pass (select retained)
open Burst (took)
set_option maxHeartbeats 3800000

def high (P g : Word) (n t : Nat) : Plan where
  width := (P.length+2)*(P.length+2)
  ops := fun i => intervals P t (tickets P g n i)
  size := fun i => by rw [intervals_length,tickets_length]

def plan (P : Word) (ns : List Nat) (n t : Nat) :=
  chain P (guide ns) n t (high P (guide ns) n t)

def highY (P : Word) (x : Row) (n m t i : Nat) :=
  read sectionY P.length (frame x (date P n t)) (start P n m t i) (P.length+2)
def highX (P : Word) (x : Row) (n m t i : Nat) :=
  read sectionZ P.length (frame x (date P n t)) (start P n m t i) (P.length+2)

variable {x : Row} {P w : Word} {n i t : Nat} {b : Bool} {ns : List Nat}

theorem finalSpot (h : Bank x P n (plan P ns n t) w) (u : w[i]?=some b) :
    let m := (plan P ns n t).width
    let s := tickets P (guide ns) n i
    highY P x n m t i=s.flatMap (showTag (regular t) (Burst.capture P) (select i n b)) ∧
    highX P x n m t i=s.flatMap (showTag (chosen t) (Burst.result P) (select i n b)) := by
  let m := (plan P ns n t).width
  let g := guide ns
  have a : Lane x (atLane P n m i) P i 0 n b
      (low P g n i t++intervals P t (tickets P g n i)) := h.get u
  have s := sections (release a)
  rw [tickets_length] at s
  exact s

theorem last (h : Bank x P n (plan P ns n t) w)
    (a : Fits ns (took n 0 w)) (d : 2^(t+1)∣P.length) :
    let m := (plan P ns n t).width
    let v := generated P n w
    gather (highY P x n m t) 0 w.length=(retained t 0 v).flatMap (Burst.capture P) ∧
    gather (highX P x n m t) 0 w.length=(took t 0 v).flatMap (Burst.result P) := by
  have q := Nat.dvd_trans (by rw [Nat.pow_succ];exact Nat.dvd_mul_right .. : 2^t∣2^(t+1)) d
  dsimp only
  rw [←kept,←accepted]
  exact ⟨outputAt a (regular_shift q) (fun _ _ u => (finalSpot h u).1),
    outputAt a (chosen_shift d) (fun _ _ u => (finalSpot h u).2)⟩

end Rule30.TrackSpool.Spindle.Reel.Rank
