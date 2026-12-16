import Rule30.DoubleRelayBobbinTrackSwitchbackJumpPeriod
import Rule30.FlareTidepoolEdited

/-! A Tidepool opening may lead into any Jump program. The power-up
strip does not use the input. A change made in the eastern source is
delivered physically, without adjusting the rest of the installation. -/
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

def goal (w : Program) (j : Nat) (b : Bool) : Row := fun i =>
  contact b (tape (w j) (wire w (j+1))) (i-6)

def closed (w : Program) (j : Nat) (b : Bool) (t : Nat) (x : Row) : Row :=
  repair (Tidepool.input x) t 5 (fun i =>
    if i<6 then goal w j b i else run (Tidepool.input x) t i)

def fixed (w : Program) (j : Nat) (b : Bool) (t : Nat) :=
  DoubleRelay.Bobbin.Track.Quiet.Dock.west t
    (Pin.past (Tidepool.input Tidepool.blank) t 6) 5 (goal w j b)

def install (w : Program) (j : Nat) (b : Bool) (t : Nat) (x : Row) : Row :=
  fun i => if i<6-↑t then fixed w j b t i else Tidepool.input x i

def frameAt (z : Row) (b : Bool) := view z (6-site b)

theorem restored (w : Program) (j : Nat) (b : Bool) (t : Nat) (x : Row) :
    run (closed w j b t x) t =
      (fun i => if i<6 then goal w j b i else run (Tidepool.input x) t i) ∧
    ∀r≤t,∀i>5-(t:Int)+↑r,run (closed w j b t x) r i=run (Tidepool.input x) r i := by
  apply restore
  intro i p
  exact if_neg (by omega)

theorem prepared (w : Program) (j : Nat) (b : Bool) (x : Row) (h : Tidepool.Opens t) :
    install w j b t x=closed w j b t x := by
  funext i
  rw [install]
  split
  next l =>
    apply DoubleRelay.Bobbin.Track.Quiet.Dock.solve
    · intro p u
      rw [(restored ..).1]
      exact (if_pos (by omega)).symm
    · intro s
      have q := Tidepool.past (Tidepool.pool Tidepool.blank) (Tidepool.pool x) h s.val s.isLt
      dsimp only [Pin.past,Beam.past]
      rw [(restored ..).2 s.val (by omega) _ (by omega),
        (restored ..).2 s.val (by omega) _ (by omega)]
      exact Prod.ext (q _ (by omega)) (q _ (by omega))
    omega
  next l =>
    have q := (restored w j b t x).2 0 (by omega) i (by omega)
    rw [run,run] at q
    exact q.symm

theorem common (w : Program) (j : Nat) (b : Bool) (t : Nat) (x y : Row)
    (i : Int) (h : i<8) : install w j b t x i=install w j b t y i := by
  rw [install,install,Tidepool.input,Tidepool.input,if_pos h,if_pos h]

theorem literal (w : Program) (j : Nat) (b : Bool) (t : Nat) (x : Row)
    (i : Int) (h : 0≤i) : install w j b t x (8+i)=x i := by
  rw [install,if_neg (by omega),Tidepool.input,if_neg (by omega),if_neg (by omega),
    show (8:Int)+i-8=i by omega]

theorem east (w : Program) (j : Nat) (b : Bool) (t : Nat) (x : Row)
    (v : Nat) (i : Int) (h : 6-(t:Int)+↑v≤i) :
    run (install w j b t x) v i=run (Tidepool.input x) v i := by
  apply light_cone
  intro k l _
  exact if_neg (by omega)

theorem openGate (w : Program) (j : Nat) (b : Bool) (x : Row) (h : Tidepool.Opens t) :
    Open w j (frameAt (run (install w j b t x) t) b) b ∧
    run (install w j b t x) t 6=Tidepool.sample x t := by
  refine ⟨?_,east _ _ _ _ _ _ _ (by omega)⟩
  intro i l
  rw [view,frameAt,view,prepared _ _ _ _ h,(restored ..).1]
  dsimp only
  rw [if_pos (by omega),goal,
    show (6:Int)-site b+(site b+i)-6=i by omega]

theorem periodic (w : Program) (j : Nat) (b : Bool) (h : Tidepool.Opens t)
    (g : Loops w j k) :
    ∃s p,0<p ∧ s+p≤2^(2*(t+entry b+45870*k))+(site b-5).toNat ∧
      ∀x,Birch.Exterior (install w j b t x) s p := by
  have r := returns (x:=install w j b t Tidepool.blank) (t:=t) (z:=6-site b)
    (b:=b) (openGate w j b _ h).1 g
  obtain ⟨s,p,d,f,q⟩ := r.exterior (by have := g.1;omega)
  refine ⟨s+(site b-5).toNat,p,d,?_,?_⟩
  · rw [Nat.add_right_comm];exact Nat.add_le_add_right f _
  intro x u
  have e := q u
  have := (layout b).1
  rw [view,view,show 6-site b-1+(-1-↑(s+u+p))= -1-↑(s+(site b-5).toNat+u+p) by omega,
    show 6-site b-1+(-1-↑(s+u))= -1-↑(s+(site b-5).toNat+u) by omega] at e
  exact (common _ _ _ _ _ _ _ (by omega)).trans (e.trans (common _ _ _ _ _ _ _ (by omega)))

end Tide
end Rule30.TrackChime.Switchback.Fork.Jump
