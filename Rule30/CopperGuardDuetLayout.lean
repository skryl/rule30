import Rule30.CopperGuardDuetBoard

/-!
The same finite installation both runs every four-state transition
and exposes the eventual command contact. Both statements are about
the actual Rule 30 trajectory of the installed row.
-/
namespace Rule30.Copper.GuardDuet.Board
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open QueueVeto
set_option maxRecDepth 8192
variable (b : Board)

open Watched.Control.Motion.Duet (Map second compute)
open Watched.Control.Motion.Duet renaming first → primary
open Watched.Control.Motion.Duet.Sync (ticks)

def corridor := stitch (fun _ => false) (Frontier.Dual.strip (b.cut-3)) b.cut b.flight
def layout := plate b.corridor b.fs b.seed
def crown : Int := 2*↑b.resolve+35
def top : Row := fun i => b.socket.base (i-b.crown)
def line := stitch b.top b.layout b.crown b.opening
def scanned := frame b.line b.opening
def signal := frame b.line b.release
def instant (m : Nat) := b.opening+ticks m
def site (m : Nat) : Int := ↑b.opening+offset b.fs.length m

theorem loaded (t : Nat) (i : Int) (h : i+↑t<b.crown) :
    run b.scanned t i=run b.layout t i :=
  light_cone (fun j _ u => lower _ _ _ _ _ (by omega))

theorem active (t : Nat) (i : Int) (h : i+↑t<b.crown) :
    run b.line (b.opening+t) (↑b.opening+i)=run b.layout t i := by
  rw [run_add,←b.loaded _ _ h,scanned,
    show frame b.line b.opening=Copper.place (run b.line b.opening) (↑b.opening)
      by funext j;rw [frame,Copper.place,Int.add_comm],translate]

theorem registers (f g : List Map) (e : b.fs=f++g) :
    let y := run b.line (b.instant f.length)
    let k := b.site g.length
    y (k+4)=primary (compute f b.seed) ∧ y (k+36)=second (compute f b.seed) := by
  have h (a : Int) (l : a≤36) :
      offset b.fs.length g.length+a+↑(ticks f.length)<b.crown := by
    rw [offset,crown,resolve,e,List.length_append,span,ticks,ticks]
    omega
  dsimp only
  rw [instant,site,Int.add_assoc,Int.add_assoc,b.active _ _ (h _ (by decide)),
    b.active _ _ (h _ (by decide))]
  exact cells _ _ _ _ _ e

theorem delivered (i : Int) (h : i≤2) :
    b.signal i=out b.corridor (core b.fs b.seed) i := by
  rw [signal,←b.opened,Ruler.add,←GuardDuet.signal]
  exact b.loaded _ _ (by unfold crown;omega)

theorem exposed :
    b.signal 0=b.bad ∧ b.signal 1=b.bad ∧ b.signal 2=(!b.bad) := by
  rw [b.delivered _ (by decide),b.delivered _ (by decide),b.delivered _ (by decide),
      bad,Bool.not_not]
  exact (code _ (holds _ _)).2.2

theorem below (i : Int) (l : i<0) : b.signal i=b.corridor i := by
  rw [b.delivered _ (by omega)]
  exact GuardDuet.west _ (holds _ _) (upper _ _ _ _ _ (b.gap).2)
    (upper _ _ _ _ _ (by have := b.gap;omega)) _ l

end Rule30.Copper.GuardDuet.Board
