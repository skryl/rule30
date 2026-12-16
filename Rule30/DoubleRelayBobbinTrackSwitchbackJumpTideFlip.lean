import Rule30.DoubleRelayBobbinTrackSwitchbackJumpTide

/-! An intervention travels through the shared opening with both
the controller and all of its future instructions left intact. -/
namespace Rule30.TrackChime.Switchback.Fork.Jump
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000
open ForwardLoom.B75.Diagonal (plate cut6 branch6 read6)
open Fir (view)
open Packet (Has)
open HiddenTile.Holly.Home.Sixteen (span)
open Beacon (Blank)
open Beacon.Long (Frame)
open ForwardLoom.B75.Diagonal (cut5 branch5 read5)
variable {x y : Row} {b : Bool} {i : Nibble} {n m : Nat}


namespace Tide
open Rotor.Front.Pair.Compass Queue.Flare
open Quick.Seven.Library.Steer.Back (repair restore)
open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)
variable {w : Program} {j t u k : Nat} {a : Int}


theorem changedEast (w : Program) (j : Nat) (b : Bool) (t u : Nat) (x : Row) (a : Int)
    (v : Nat) (i : Int) (h : 6-(t:Int)+↑(u+v)≤i) :
    run (veto (install w j b t x) u a) v i=run (veto (Tidepool.input x) u a) v i := by
  apply light_cone
  intro r p _
  rw [veto,veto,east _ _ _ _ _ _ _ (by omega)]

theorem changedWest (w : Program) (j : Nat) (b : Bool) (x : Row)
    (g : Tidepool.Recovery t u k a) (v : Nat) (l : u+k+v≤t)
    (i : Int) (h : i<6-(t:Int)+↑(u+k+v)) :
    run (veto (install w j b t x) u a) (k+v) i=run (install w j b t x) (u+k+v) i := by
  induction v generalizing i with
  | zero =>
    have r := g.remote
    rw [Nat.add_zero,Tidepool.clear _ _ _ (by omega),Nat.add_zero]
  | succ v ih =>
    have e (p : Int) (q : p≤6-(t:Int)+↑(u+k+v)+1) :
        run (veto (install w j b t x) u a) (k+v) p=run (install w j b t x) (u+k+v) p := by
      by_cases m : p<6-(t:Int)+↑(u+k+v)
      · exact ih (by omega) _ m
      rw [changedEast _ _ _ _ _ _ _ _ _ (by omega),east _ _ _ _ _ _ _ (by omega),
        run_add _ k v,run_add _ (u+k) v]
      exact Tidepool.past (Tidepool.resetAfter (Tidepool.pool x) g.aligned g.remote)
        (Tidepool.reset (Tidepool.pool x) (u+k) g.aligned) g.slotAfter v (by omega) _ (by omega)
    rw [←Nat.add_assoc,←Nat.add_assoc,run,run,Rule30.step,Rule30.step,e _ (by omega),
      e _ (by omega),e _ (by omega)]

def modified (w : Program) (j : Nat) (b : Bool) (x : Row) (t u : Nat) (a : Int) :=
  run (veto (install w j b t x) u a) (t-u)

theorem switched (w : Program) (j : Nat) (b : Bool) (x : Row)
    (g : Tidepool.Recovery t u k a) :
    Open w j (frameAt (modified w j b x t u a) b) b ∧
    modified w j b x t u a 6=Tidepool.edited x t u a := by
  have e := g.early
  refine ⟨fresh (openGate w j b x g.slot).1 ?_,changedEast _ _ _ _ _ _ _ _ _ (by omega)⟩
  · intro i p
    rw [frameAt,frameAt,view,view,modified]
    have z := changedWest w j b x g (t-(u+k)) (by omega) (6-site b+i) (by omega)
    rwa [Nat.add_sub_of_le e,show k+(t-(u+k))=t-u by omega] at z

end Tide
end Rule30.TrackChime.Switchback.Fork.Jump
