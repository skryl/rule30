import Rule30.DoubleRelayBobbinTrackSevenWheelJetPace

/-! Launch at the real command through a tap-dependent route with tap-independent duration. The physical preparation uses only strict past at the western boundary. -/
namespace Rule30.TrackChime.Seven.Wheel.Jet
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Ready)
open HiddenTile.Fir (view)
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin.Track.Latch
open DoubleRelay.Bobbin.Track.Latch.Duo
open ForwardLoom.B75
open Sprint (D Q hops)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2200000

namespace Pace
variable (s : Pace) (x : Row) (p : Program) (a : Harbor.Lane)

def index := turnAt s.time
def tape := Harbor.terminal a (Harbor.program (policy p (phase s.index)) 0 (control p (s.index+1)))
def mounted := Post.mount x s.time s.k (s.cable (s.tape p a))
def edit := Quiet.Beam.veto (s.mounted x p a) s.time s.pos

theorem clock : 1048576*s.index=reach s.time := Jet.whole s.whole

theorem phaseAt : (phase s.index).val=s.time%7 :=
  (congrArg (·%7) s.clock).trans (Jet.phaseAt _)

theorem keep (u : Nat) (j : Int) (l : s.tap+↑u≤j) : run (s.mounted x p a) u j=run x u j := by
  apply Post.keep
  rwa [s.toPlan.start]

theorem contact : run (s.mounted x p a) s.time s.pos=s.bit x :=
  s.keep x p a _ _ (by unfold Plan.tap;omega)

theorem landed :
    Ready (Harbor.port (run (s.mounted x p a) (1048576*s.index+12915)))
      (s.tape p a) (Courier.label (s.bit x)) := by
  have e : 1048576*s.index+12915=s.time+(Q*rounds s.time+2110066) := by
    rw [s.clock,reach]
    omega
  rw [e,run_add]
  apply s.dock
  rw [Plan.bit,←s.placed]
  exact Post.launched ..

theorem column :
    Diagonal.data (s.mounted x p a) s.index=s.bit x ∧
    Diagonal.enable (s.mounted x p a) s.index=true := by
  have g := Harbor.line (a:=a) (y:=Harbor.program (policy p (phase s.index)) 0
    (control p (s.index+1))) (s.landed x p a)
  rw [←run_add,←run_add] at g
  exact g

theorem veto :
    run (s.edit x p a) (Q*rounds s.time+2110728) 17= !s.bit x ∧
    run (s.edit x p a) (Q*rounds s.time+2110729) 17=true := by
  have e : Courier.Port (Post.source (s.edit x p a) s.k)
      (s.cable (s.tape p a)) (!s.bit x) := by
    rw [edit,Plan.bit,←s.placed]
    exact Post.toggle ..
  have g := Harbor.line (a:=a) (y:=Harbor.program (policy p (phase s.index)) 0
    (control p (s.index+1))) (s.dock e)
  rw [←run_add,←run_add] at g
  exact g

theorem ready :
    Ferry.Equipped (s.mounted x p a) p (s.index+1)
      (p.next (phase s.index) (Harbor.state a) (s.bit x)) := by
  have g := Harbor.update (p:=policy p (phase s.index)) (d:=0) (a:=a)
    (y:=control p (s.index+1)) (s.landed x p a)
  rw [←run_add,show 1048576*s.index+12915+1035661=1048576*(s.index+1) by omega] at g
  exact g

end Pace

end Rule30.TrackChime.Seven.Wheel.Jet
