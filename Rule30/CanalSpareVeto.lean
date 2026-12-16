import Rule30.CanalSpareRead
import Rule30.WatchHeadCanalNeedleReject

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

/-! A toggle at launch invalidates every parse with the
previous head. No edit is made on an ordinary orbit. -/
variable (n : Nat)

def trial (i : Int) :=
  (link q n).cutLead (seed q v n) 0 q.tick (i+↑q.tick)

theorem noRead {b : Bool} {w : Word} (h : age 0 v+q.elapsed=age q.command (b::w))
    (k : Nat) (u : Word) :
    ¬Queue.Binary.parse (clock q v n) q.width (trial q v n) k (b::u)=true := by
  apply Queue.Binary.noHead (c:=clock q v n) (n:=q.elapsed) h
  have e : trial q v n=fun i =>
      Copper.flip (run (seed q v n) q.tick) (site q n) (i+↑q.tick) := by
    funext i
    rw [trial,Wire.cutLead,Wire.resetRun,
      show (link q n).time=q.tick from rfl,Nat.add_zero,if_neg (by omega),Nat.sub_self]
    rfl
  rw [rank,e]
  change Rightmost _ (frame (seed q v n) q.tick) (anchor q n)
  constructor
  · dsimp only
    rw [frame,Copper.flip,if_pos (by unfold anchor;omega)]
    simp
  intro i l
  dsimp only
  rw [frame,Copper.flip,if_neg (by unfold anchor at l;omega)]

end Rule30.Copper.Spare
