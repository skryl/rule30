import Rule30.CopperGuardTrackSimulation

/-!
The ordinary launch head and its later contact have the same
moving coordinate. Two separate interventions test the link.
Changing the launch removes that parse and reverses the later
contact. Changing the contact alone silences the fixed alarm.
-/
namespace Rule30.Copper.GuardTrack
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine start input letter cost stream middle slot)
open Track (machine)
open Queue.Flare.Focus.Path (live)
set_option maxRecDepth 8192

open GuardDuet (Board)
open Watched.Control.Motion.Duet (Map State second compute)
open Watched.Control.Motion.Duet renaming first → primary

open QueueVeto.Frontier.Trace (edit)

variable (d : Driver) (P w : Word) {h : Nat} (a : 10≤h) (l : w.length=size h)

def ray := (rig d P w a).pin
def site (t : Nat) := (rig d P w a).point t (ray d P w a)
def launch := date d P w a (last h)
def crossing := (rig d P w a).visit
def onRay (t : Nat) := edit (boot d P w a l) (t-date d P w a 0) (site d P w a t)

theorem timing (a : 10≤h) (l : w.length=size h) :
    date d P w a 0<launch d P w a ∧ launch d P w a<(rig d P w a).opening ∧
      (rig d P w a).opening<crossing d P w a := by
  have y := matched d P w a l
  have g : launch d P w a=(rig d P w a).tick (input w) := y.launch
  have v : 0<last h := by unfold last rank;omega
  exact ⟨y.ordered _ _ v (show last h≤last h+1 by omega),g.symm ▸ y.follow,y.interval.2.2.1⟩

theorem translated (t : Nat) (e : date d P w a 0≤t) (u : Nat) :
    onRay d P w a l t u=(rig d P w a).changeAt t (date d P w a 0+u) := by
  rw [onRay,Board.changeAt,edit,edit,later _ _ _ _ _ _ e]
  by_cases f : u<t-date d P w a 0
  · rw [if_pos f,if_pos (by omega)]
    exact (run_add _ _ _).symm
  rw [if_neg f,if_neg (by omega),show u-(t-date d P w a 0)=date d P w a 0+u-t by omega]
  rfl

theorem stageLink :
    let F := launch d P w a
    let C := crossing d P w a
    let U := date d P w a 0
    let z := boot d P w a l
    (clock d P w a).tap (last h+1)=ray d P w a ∧
    run z (F-U) (site d P w a F)=chosen w h ∧
    run z (C-U) (site d P w a C)=chosen w h ∧
    onRay d P w a l F (C-U) (site d P w a C)=(!chosen w h) := by
  obtain ⟨q,e,r⟩ := timing d P w a l
  have m := matched d P w a l
  have j : launch d P w a=(rig d P w a).tick (input w) := m.launch
  dsimp only
  rw [later _ _ _ _ _ _ (Nat.le_of_lt q),later _ _ _ _ _ _ (by omega),
    translated _ _ _ _ _ _ (Nat.le_of_lt q),Nat.add_sub_of_le (by omega),j]
  rw [←(answer d P w a).2.1]
  exact ⟨(rig d P w a).tap_eq _ _,m.chain⟩

theorem erased (j : Nat) (v : Word) :
    ¬parsed d P w a (last h)
      (onRay d P w a l (launch d P w a) (time d P w a (last h))) j ((!chosen w h)::v) := by
  have q := Nat.le_of_lt (timing d P w a l).1
  have m := matched d P w a l
  have g : launch d P w a=(rig d P w a).tick (input w) := m.launch
  unfold parsed window
  rw [show time d P w a (last h)=launch d P w a-date d P w a 0 from rfl,
    translated _ _ _ _ _ _ q,Nat.add_sub_of_le q,
    show date d P w a (last h)=launch d P w a from rfl,g,←(answer d P w a).2.2]
  exact m.erased _ _ _

theorem blocked (u : Nat) :
    ¬Watched.alarm.fires (onRay d P w a l (crossing d P w a) u) := by
  obtain ⟨q,e,r⟩ := timing d P w a l
  rw [translated _ _ _ _ _ _ (by omega)]
  exact (rig d P w a).suppressed _

end Rule30.Copper.GuardTrack
