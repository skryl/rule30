import Rule30.DoubleRelayBobbinTrackRetryWallMotion

/-! The new comparison happens at a different date on each ray.
The first mismatching pair still carries the required physical bit.
The clock projection agrees with Seek at every hold. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Wall
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Diagonal (Column)
set_option Elab.async false

variable (p : CTS.Program)
local notation "Q" => Queue.panel p
local notation "D" => Queue.Diagonal.date p

def readout (u : Trigger) (C : Column) :=
  if C (first p u)=C (second p u) then none else some (C (first p u))

theorem take (u : Trigger) (C : Column) :
    step p u C=let (o,v) := Rail.Seek.take p (load p u) (readout p u C)
      (o,move p u v) := rfl

variable (w : Word)
local notation "X" => Encoding.row (Queue.code p) w
local notation "F" => Rail.record p X
local notation "S" => Rail.Seek.memory p F
local notation "U" => visit p (run X)

theorem observe (k t : Nat) : ray (run X) k t=Ruler.frame X t (-↑k) := by
  rw [ray,Ruler.frame,show (↑t:Int)-↑k= -↑k+↑t by omega]

theorem direct (u : Trigger) :
    let z := load p u
    ray (run X) (D z.rank) (first p u)=
      Rail.raw p F z.rank 0 (Rail.Seek.phase p z.value z.channel) := by
  let z := load p u
  have e := Rail.reduce p w z.rank (first p u)
  have a := right_phase p u
  dsimp only at a ⊢
  unfold z at e
  rw [a,Rail.reduce] at e
  rw [observe,Queue.Diagonal.position,Rail.exposed p w (Nat.zero_le _)]
  exact e.symm

theorem contact_eq (u : Trigger) {k : Nat} (l : k≤D (load p u).rank) :
    readout p u (ray (run X) k)=Rail.Seek.seen p F k (load p u) := by
  let z := load p u
  have e := Rail.Seek.discrepancy p w z.rank (first p u)
  have r := Queue.Diagonal.position p z.rank
  rcases Nat.eq_or_lt_of_le l with h|h
  · subst k
    have neg : ray (run X) (D z.rank) (first p u)≠ray (run X) (D z.rank) (second p u) := by
      rw [observe,observe,r]
      exact Ne.symm e.1
    rw [readout,if_neg neg,Rail.Seek.seen,Rail.Seek.found]
    exact congrArg some (direct p w u)
  have pos : ray (run X) k (first p u)=ray (run X) k (second p u) := by
    rw [observe,observe]
    exact (e.2 (-↑k) (by unfold z at r ⊢;omega)).symm
  rw [readout,if_pos pos,Rail.Seek.seen,Rail.Seek.searching p w h]

theorem seeking (k : Nat) : k≤D (S k).rank := by
  obtain ⟨n,a,b⟩ := Rail.Seek.cover p k
  obtain ⟨l,h⟩ := Rail.Seek.stored p w a b
  have y := (Rail.Seek.compact p w a b).1
  rw [Rail.Seek.Memory.rank,y]
  cases e : (S k).pending with
  | none => simpa [Rail.Seek.Memory.channel,e,index] using h.mp e
  | some x => simpa [Rail.Seek.Memory.channel,e,index] using b

theorem fits (k : Nat) : (S k).value<extent p (S k).value := by
  obtain ⟨n,a,b⟩ := Rail.Seek.cover p k
  have y := Rail.Seek.compact p w a b
  dsimp only at y
  rw [extent,y.1,capacity,width]
  exact Nat.lt_of_lt_of_le y.2.2 (Nat.pow_le_pow_right (by decide) (by omega))

theorem projected (k : Nat) : load p (U k)=S k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have a : k≤D (load p (U k)).rank := by rw [ih];exact seeking p w k
    have r : U (k+1)=move p (U k) (S (k+1)) := by
      rw [visit,take,contact_eq p w _ a,ih]
      rfl
    rw [r,represented p _ _ (fits p w _)]

theorem same (k : Nat) : result p (run X) k=Rail.Seek.result p F k := by
  have a : k≤D (load p (U k)).rank := by rw [projected];exact seeking p w k
  rw [result,take,contact_eq p w _ a,projected]
  rfl

theorem delivered (k : Nat) (h : Option Bool) :
    result p (run X) k=some h ↔ ∃n,k=D (3*n+2) ∧ h=(tape p w n).head? := by
  rw [same,Rail.Seek.emitted]

end Rule30.DoubleRelay.Bobbin.Track.Retry.Wall
