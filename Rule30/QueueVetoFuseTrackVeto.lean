import Rule30.QueueVetoFuseTrackSingle

/-! One-site intervention on the genuine high. The resulting
column stays on the original eleven-tick background forever. -/
namespace Rule30.QueueVeto.FuseTrack
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Flare (Base same inspect interior)
open Queue.Flare.Mill (slide slideRun)
open Queue.Fast (Clock)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
open TrackSignal
open Quick.Seven.Library.Steer.Back (repair restore)
set_option maxRecDepth 8192
set_option Elab.async false

open Queue.Flare

def altered (x : Row) (T t : Nat) :=
  if t<T then run x t 0 else
    run (Copy.flip (run x T) (siteAt T)) (t-T) 0

theorem veto {x : Row} {T : Nat} (g : Ready x T) (p : run x T (siteAt T)=true)
    (t : Nat) : altered x T t=beat t := by
  rw [altered]
  split
  next l =>
    rw [before g (Nat.le_of_lt l) _ (by decide),Int.add_zero];rfl
  have a : Face (Copy.flip (run x T) (siteAt T)) (siteAt T) := by
    constructor
    · intro i l
      rw [Copy.flip,if_neg (by omega)];exact g.1 _ l
    intro i l h
    rw [Copy.flip,if_neg (by omega)];exact g.2 _ l h
  have z := afterLock a (by rw [Copy.flip,if_pos rfl,p];rfl) (t-T)
  rw [Nat.add_sub_of_le (by omega)] at z
  exact z

theorem vetoed (P : Word) (t : Nat) :
    altered (single P false).seed (single P false).ticks t=beat t := by
  let a := single P false
  exact veto (a.gap (Nat.le_refl _) _ (a.state (genuine P false))) (reading P false) t

end Rule30.QueueVeto.FuseTrack
