import Rule30.CanalSparePin
import Rule30.CanalSpareLoss

namespace Rule30.Copper.Spare
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Dial.Collision (Wire)
open Pulse (Word)
open Queue.Binary (age body)
open Queue.Flare.Focus.Path (live state)
open Queue.Tower.Sentry.Canal
open Repetition
open Ruler (frame)
open GuardFork (Socket)
open Dart (Ray)
set_option maxRecDepth 4096
set_option Elab.async false
variable (q : Socket) (v : Word)

/-! The finite contact row and its unique right-bounded past.
No input bit is passed to the installer except via the physical
carrier. The length n+2 of its flight is arbitrary. -/
variable (n : Nat)
def link : Wire where
  x _ := false
  hi := 0
  clear _ _ := rfl
  nonneg := Int.le_refl _
  time := q.tick
  span := n+2
  pos := by omega
  extra := 0

local notation "s" => link q n
def site := (s).lead 0
def board : Row := fun i =>
  if i<site q n then (s).board false i else actual q v (i-site q n)
def bound := site q n+height q+↑q.width
def seed := Edge.rewind (board q v n) (bound q n) q.tick

theorem positive : q.tick<site q n := by
  have : q.tick=(s).time := rfl
  have a := (s).safe
  change _ < (s).tip-1-↑(0:Nat)
  unfold Wire.links Wire.contact at a
  unfold Wire.tip Wire.hub
  generalize link q n=c at *
  unfold Wire.links Wire.contact
  omega

theorem bounded (i : Int) (l : bound q n<i) : board q v n i=false := by
  unfold bound at l
  have := tall q
  rw [board,if_neg (by omega),high q _ _ (by omega),q.north _ (by omega)]

theorem placed : run (seed q v n) (s).time=board q v n :=
  (Edge.restored (bounded q v n) q.tick).1

theorem finite : Edge.Finite (seed q v n) :=
  ⟨_,(Edge.restored (bounded q v n) q.tick).2 0 (Nat.zero_le _)⟩

theorem east (i : Int) (h : site q n≤i) :
    run (seed q v n) (s).time i=actual q v (i-site q n) := by
  rw [placed,board,if_neg (by omega)]

theorem ready {w : Word} (e : age 0 v+q.elapsed=age q.command w) :
    let z := seed q v n
    (s).Loaded (!w.headD true) z ∧
    run z (s).time ((s).lead 0)=(!w.headD true) ∧
    run z (s).time ((s).lead 0+1)=false := by
  have h : run (seed q v n) (s).time (site q n)=(!w.headD true) := by
    rw [east q _ _ _ (by omega),Int.sub_self,(observed q v e).1]
  have g : run (seed q v n) (s).time (site q n+1)=false := by
    rw [east q _ _ _ (by omega),show site q n+1-site q n=1 by omega,(observed q v e).2]
  refine ⟨⟨?_,?_⟩,h,g⟩
  · intro i l
    rw [placed,board,if_pos (show i<site q n from l)]
    rfl
  change (run _ _ (site q n) || run _ _ (site q n+1))=_
  rw [h,g,Bool.or_false]

end Rule30.Copper.Spare
