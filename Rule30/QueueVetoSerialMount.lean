import Rule30.QueueVetoCarryPast

/-! Prepare a fresh Flare and Vane contact at an arbitrary late
time. All changes are to the initial row, strictly west of a
chosen ray. The earlier window can contain other live contacts. -/
namespace Rule30.QueueVeto.Serial
open Rotor.Front.Pair.Compass.Queue (Fast.Clock)
open HiddenTile.Ivy.Fifo (Word line)
open Penta.Veil (rank period readAt)
open Penta.Chorus (place deadline Slot mount)
open TagRelay.Apex.Beacon.Long (test count)
open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 1800000
open Quick.Seven.Library.Steer.Back (repair restore)

def site (H : Nat) := place H 1+279
def cut (s H : Nat) := site H-1-↑s
def base (x : Row) (H : Nat) := mount H x 1 (site H)
def face (x : Row) (H : Nat) := Chorus.install (deadline H) (base x H)
def prepare (x : Row) (s H : Nat) := repair x s (site H-2) (face (run x s) H)

variable (x : Row) (s H : Nat) (h : 1≤H)

theorem height : site H=437+143*(H:Int) := by unfold site place;omega

include h

theorem wire : Chorus.Wire (base x H) H 1 (run x 1 (site H)=true) := by
  refine ⟨⟨h,by decide⟩,Slot.cover ..,?_⟩
  rw [base,Slot.same]

theorem same (i : Int) (l : site H-1≤i) : face x H i=x i := by
  have a : 2-↑(deadline H)+↑(0:Nat)≤i-279 := by unfold site place at l;omega
  have g := Chorus.rays (wire x H h).input.toReadyAt 0 (i-279) a
  rw [Int.sub_add_cancel] at g
  have b := Slot.retained (H:=H) (t:=1) x (site H) 0 i (by omega)
  rw [Penta.Chorus.delta,show place H 1-site H= -279 by unfold site;omega] at b
  exact g.trans b

theorem loaded : run (prepare x s H) s=face (run x s) H :=
  (restore (x:=x) (t:=s) (r:=site H-2) (y:=face (run x s) H)
    (fun i l => same _ H h _ (by omega))).1

theorem east (i : Int) (l : cut s H≤i) : prepare x s H i=x i := by
  have b := restore (x:=x) (t:=s) (r:=site H-2) (y:=face (run x s) H)
    (fun j v => same _ H h _ (by omega))
  exact b.2 0 (by omega) i (by unfold cut at l;omega)

theorem right (u : Nat) (i : Int) (l : cut s H+↑u≤i) :
    run (prepare x s H) u i=run x u i := by
  have e := Ruler.same (east x s H h) u (i-↑u) (by omega)
  rwa [frame,frame,Int.sub_add_cancel] at e

theorem captured :
    run (prepare x s H) (s+1) (site H)=run x (s+1) (site H) :=
  right x s H h _ _ (by unfold cut;omega)

theorem active :
    TrackChime.Cycle.Active (run (prepare x s H) (1+(s+deadline H+1034844))) 1048576 := by
  rw [show 1+(s+deadline H+1034844)=s+(deadline H+1+1034844) by omega,
    run_add,loaded x s H h]
  exact Carry.stored (Chorus.covered (wire (run x s) H h).input.toReadyAt)

theorem exterior :
    ∃a b,0<b ∧ HiddenTile.Birch.Exterior (prepare x s H) a b := by
  have g : Chorus.Fits (run (prepare x s H) (s+deadline H)) := by
    rw [run_add,loaded x s H h]
    exact Chorus.covered (wire (run x s) H h).input.toReadyAt
  obtain ⟨a,b,p,_,u⟩ := Chorus.exterior g
  exact ⟨a,b,p,u⟩

end Rule30.QueueVeto.Serial
