import Rule30.ForwardLoomLensSimulation

/-! Both actual releases agree everywhere below the pin. Any
upper continuation, even one with no Queue structure at all,
has exactly the history dictated by that one physical cell. -/
namespace Rule30.SparseTag.Ratio.Lens
open ForwardLoom.Scale (detector stop)
open ForwardLoom.Balance (Station board below keepBelow)
open ForwardLoom.Weave (score)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (elapsed state)

variable (n : Nat) (b : Bool)

def release := run (start n b) (station n).ticks

theorem same (i : Int) (h : i<(station n).point) :
    release n true i=release n false i := by
  rw [release,release,start,start,Station.start,Station.start,
    ((station n).restored _).1,((station n).restored _).1]
  exact below _ _ _ _ h

theorem universal (x : Row) (a : ∀i,i<(station n).point → x i=release n false i)
    (t : Nat) :
    detector.fires (run x t) ↔ t=delayTime n+1224 ∧ x (station n).point=true := by
  have q := keepBelow ((station n).installed (entry n false)) a
  have f (b : Bool) :
      ForwardLoom.Weave.score (station n).tape b=(station n).threshold+b.toNat := by
    have g := margin n b
    rw [pin] at g
    exact g
  have z := q.late rfl (by rw [f];omega) t
  rw [←Station.point,f] at z
  rw [z,delayTime]
  cases x (station n).point <;> simp

theorem opens : 0<(station n).ticks := by
  have g : 0<index n := by unfold index;omega
  have h := Focus.Path.earlier (loaded n true) rfl (path n).live g
  have a : 0<age n := by rw [ageEq];exact Nat.lt_of_le_of_lt (Nat.zero_le _) h
  rw [duration,←period n true]
  exact Nat.mul_pos (clock n true).positive a

theorem fixed (x : Row) :
    start n b=Quick.Seven.Library.Steer.Back.repair ((station n).source (entry n b))
      (station n).ticks ((station n).point-1)
      (board x (station n).tape (station n).threshold) :=
  (station n).dummy ((station n).source (entry n b)) x (opens n)

open ForwardLoom.Balance (changed neighbor)

def priorRow := run (start n b) ((station n).ticks-1)
def neighborRow := changed (priorRow n b) (station n).point

theorem preceding : step (priorRow n b)=release n b := by
  rw [priorRow,←run,show ((station n).ticks-1).succ=(station n).ticks by
    have := opens n;omega]
  rfl

theorem neighborEffect : detector.eventually (neighborRow n b) ↔ b=false := by
  have e : ¬detector.fires (priorRow n b) := by
    rw [priorRow,←(actual n b).1]
    exact (actual n b).2.2.2 _ (by omega)
  have f : 1<(station n).point := by rw [(geometry n).1];omega
  rw [neighborRow,ForwardLoom.Balance.subsequent _ (ForwardLoom.Balance.dark _ f e),
    ForwardLoom.Balance.shifted (station n) (entry n b) _ (preceding n b),←edit,intervention]

theorem neighborOnly (i : Int) :
    neighborRow n b i≠priorRow n b i ↔ i=neighbor (priorRow n b) (station n).point :=
  ForwardLoom.Balance.single ..

end Rule30.SparseTag.Ratio.Lens
