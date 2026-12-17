import Rule30.TrackFlagSliceBlocks

/-! A rolling suffix ending at a possible report begins after
all earlier groups have finished, yet before the current group
begins. No partial packet precedes the first observed transfer. -/
namespace Rule30.TrackPairRead.Slice
open TrackFlag.Glide (P pos)
open Cluster (logs tower group digits start)
open Solo (finish)
set_option Elab.async false
set_option maxHeartbeats 1800000

def beginAt (m t : Nat) := t+1-logs (m+1) t

variable {p : CTS.Program} {q m e j a b : Nat}

theorem separated (v : 0<q) (m : Nat) (h : a<b) :
    2*(start q m a+digits q a)≤start q m b := by
  have z : 0<digits q a := Nat.mul_pos v (Nat.two_pow_pos _)
  have d : digits q a+1<digits q b := by
    have u := Nat.mul_le_mul_left q (Nat.pow_le_pow_right (by decide : (2:Nat)>0)
      (by omega : 64*a+2≤64*b))
    rw [Nat.pow_add,←Nat.mul_assoc] at u
    unfold digits at *;omega
  have l := Cluster.stepTower m (show digits q a<digits q a+1 by omega)
  have k := Cluster.stepTower m d
  have y : digits q a<start q m a :=
    Nat.lt_of_le_of_lt (Cluster.tall m _) (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.le_mul_of_pos_left _ v))
  have u := Nat.mul_le_mul_left q (Nat.pow_le_pow_right (by decide : (2:Nat)>0)
    (by omega : tower m (digits q a)+2≤tower m (digits q b)))
  rw [Nat.pow_add,←Nat.mul_assoc] at u
  unfold start at *;omega

theorem band (p : CTS.Program) (m e : Nat) :
    start (P p) m (group e)≤last p m e ∧
    last p m e<start (P p) m (group e)+digits (P p) (group e) := by
  have h := Cluster.band p m (finish p e+6)
  dsimp only [Cluster.liftTime] at h
  rw [Solo.appointed] at h
  rw [last,Nat.add_assoc]
  exact h

theorem early (p : CTS.Program) (m e : Nat) :
    beginAt m (last p m e)≤start (P p) m (group e) := by
  obtain ⟨l,h⟩ := band p m e
  have d := Cluster.range (pos p) (Cluster.groupPos e) m l
  unfold beginAt;omega

theorem past (p : CTS.Program) (m : Nat) (l : 0<j) (h : j<group e) :
    last p m j<beginAt m (last p m e) := by
  have d := separated (pos p) m (Nat.lt_of_le_of_lt (Cluster.floor l) h)
  have k := (band p m j).2
  have u := (band p m e).1
  have f := Cluster.half m (last p m e)
  unfold beginAt;omega

theorem future (p : CTS.Program) (m : Nat) (h : group e≤j) :
    beginAt m (last p m e)+4≤first p m j := by
  have a := early p m e
  have y := Cluster.monotone (pos p) m (Cluster.groupPos e) h
  have g := Solo.room p j
  have x : start (P p) m (group e)≤Cluster.origin (P p) m (group e) := by
    rw [Cluster.origin,Cluster.head]
    exact Nat.le_add_right ..
  unfold first shift
  omega

end Rule30.TrackPairRead.Slice
