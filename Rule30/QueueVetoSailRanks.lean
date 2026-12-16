import Rule30.QueueVetoSailEdge

/-! After the second contact, only ranks outside the entire
installed payload could need new addresses. No address changes
on the ordinary run. -/
namespace Rule30.QueueVeto.Sail
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Swell (answer due)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool (Guard guard neighborhood)
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch
  (Plan outside path flip word sensor switched good result First mark heard silence contact)
open Rule30.Penta.Match.Tide renaming Lane → TapeLane
open Rule30.TideKernel.Watch (tone mode)
open Swell (plan expected report)
open HiddenTile.Ivy.Fifo (cursor table)

namespace Job

variable (u : Job)

def anchor (k : Nat) := Surf.upper u.a u.b u.w k

def rank (k : Nat) :=
  if k<3 then Swell.rank u.a u.b k else
  if 36≤u.anchor k then u.anchor k else u.clock.tap k-↑u.contact

def view : View := fun t k => u.movie (1+t) (u.rank k+↑(1+t:Nat))
def stamp := Needle.walk u.program u.view 1

theorem transport (x : Row) (k t : Nat) :
    run (Ruler.frame x k) t=Ruler.frame (run x t) k := by
  funext i
  have f := congrFun (Ruler.add x k t) (i-↑t)
  rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel] at f
  rw [←f,Ruler.frame,←run_add,Nat.add_comm t]
  congr 1
  omega

theorem carry (k : Nat) :
    Rightmost (Ruler.frame (run u.raw u.contact) (2^k))
      (run u.raw u.contact) (u.anchor k+↑u.contact) := by
  rw [←transport]
  exact (Surf.edge u.a u.b u.w k).after _

theorem sameRank (k : Nat) (h : 36≤u.anchor k) :
    u.clock.tap k=u.anchor k+↑u.contact := by
  apply (u.edge k).unique
  exact Ruler.Logic.replicates (u.carry k) (fun x l => u.east u.contact x (by omega))

theorem readdress {k : Nat} (l : 3≤k) : u.rank k+↑u.contact=u.clock.tap k := by
  rw [rank,if_neg (by omega)]
  split
  · exact (u.sameRank k ‹_›).symm
  omega

theorem remote {k : Nat} (l : k≤Surf.extent u.w) : 440≤u.anchor k := by
  have z := (Surf.install u.w).earlier l
  rw [anchor,Surf.located _ _ _ l]
  unfold Surf.shift
  omega

theorem retained {k : Nat} (l : k≤Surf.extent u.w) :
    u.rank k=Surf.rank u.a u.b u.w k := by
  have v := u.remote l
  rw [rank,Surf.rank,if_pos (by omega : 36≤u.anchor k)]
  rfl

theorem bank {k : Nat} (l : 3≤k) (g : k≤Surf.extent u.w) (t : Nat) :
    u.view t k=Surf.scene u.a u.b u.w t k := by
  have v := u.remote g
  rw [view,u.retained g,Surf.physical,Surf.rank,if_neg (by omega)]
  unfold anchor at v
  exact u.east _ _ (by omega)

theorem natural (i : u.i=false) (j : u.j=false) (t : Nat) :
    u.movie t=run u.raw t := by
  rw [movie,i,j]
  exact Tidepool.Watch.natural _ _ (Swell.inactive u.a u.b) t

theorem ordinaryRank (i : u.i=false) (j : u.j=false) (k : Nat) :
    u.rank k=Surf.rank u.a u.b u.w k := by
  by_cases l : k<3
  · rw [rank,Surf.rank,if_pos l,if_pos l]
  have z := u.edge k
  rw [post,u.natural i j] at z
  have v := z.unique (u.carry k)
  rw [Surf.rank,if_neg l]
  have h := (u.readdress (by omega : 3≤k)).trans v
  unfold anchor at h
  omega

theorem ordinaryView (i : u.i=false) (j : u.j=false) :
    u.view=Surf.scene u.a u.b u.w := by
  funext t k
  rw [view,u.natural i j,u.ordinaryRank i j]
  rfl

end Job

end Rule30.QueueVeto.Sail
