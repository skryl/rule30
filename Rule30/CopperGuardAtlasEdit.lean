import Rule30.CopperGuardAtlasRead

/-!
Two single-site counterfactuals, separate from the ordinary
orbit. The first edit destroys the correct head parse and
changes the later sample. The second silences the station.
-/
namespace Rule30.Copper.GuardAtlas
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine start input letter cost stream middle slot)
open Track (machine)
open Queue.Flare.Focus.Path (live)
open GuardTrack (table source atCommand size chosen)
set_option maxRecDepth 8192

open GuardDuet (Board)
open Watched.Control.Motion.Duet (Map State second compute)
open Watched.Control.Motion.Duet renaming first → primary

open QueueVeto.Frontier.Trace (edit)
variable (f : Word → Bool) (x : Word)

def flip (t : Nat) := edit (row f x) (t-date f x 0)
  ((board f x).point t (board f x).pin)
def crossing := (board f x).visit
def launch := date f x (index x)

theorem before : date f x 0≤crossing f x :=
  Nat.le_of_lt (Nat.lt_trans (Nat.lt_trans (first f x) (ahead f x))
    (matched f x).interval.2.2.1)

theorem translated (t : Nat) (e : date f x 0≤t) (u : Nat) :
    flip f x t u=(board f x).changeAt t (date f x 0+u) := by
  rw [flip,Board.changeAt,edit,edit,after _ _ _ e]
  by_cases g : u<t-date f x 0
  · rw [if_pos g,if_pos (by omega),origin,←run_add]
  rw [if_neg g,if_neg (by omega),show u-(t-date f x 0)=date f x 0+u-t by omega]

theorem opposite :
    let b := board f x
    flip f x (launch f x) (b.visit-date f x 0) (b.point b.visit b.pin)=f x := by
  have e : date f x 0≤(board f x).visit := before _ _
  have g : launch f x=(board f x).tick (bootTape f x) := (matched f x).launch
  dsimp only
  rw [translated f x (launch f x) (Nat.le_of_lt (first f x)),Nat.add_sub_of_le e,g]
  exact (matched f x).chain.2.2.trans (by rw [(values f x).2.2,Bool.not_not])

theorem erased (j : Nat) (v : Word) :
    ¬parsed f x (index x) (flip f x (launch f x) (time f x (index x))) j (f x::v) := by
  have g := matched f x
  have e : date f x (index x)=(board f x).tick (bootTape f x) := g.launch
  unfold parsed window
  rw [launch,time,translated _ _ _ (Nat.le_of_lt (first f x)),
    Nat.add_sub_of_le (Nat.le_of_lt (first f x)),e,←(values f x).2.1]
  exact g.erased _ _ _

theorem blocked (u : Nat) : ¬Watched.alarm.fires (flip f x (crossing f x) u) := by
  rw [translated _ _ _ (before f x)]
  exact (board f x).suppressed _

end Rule30.Copper.GuardAtlas
