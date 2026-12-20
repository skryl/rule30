import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnTempoShadow

/-!
An odd hold generates the opposite direction at age one. Inverting
that one generated cell makes the next update run in the opposite
direction, preserving both input bits. The resulting trajectory
is still certified at every later poll.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo
open Packet (Has)
open HiddenTile.Relay (put)
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500

def reverse (u : Pulse.State) : Pulse.State := {u with dir:=!u.dir}
def mutation (s : Pulse.State) (k : Nat) :=
  Pulse.alter (Rule30.run (poll (endless s) k) 1) (site k+2)
def trial (s : Pulse.State) (k : Nat) := Rule30.run (mutation s k) 12287

variable {s u : Pulse.State} {k : Nat} {z : Row}

theorem only (s : Pulse.State) (k : Nat) (i : Int) :
    mutation s k i≠Rule30.run (poll (endless s) k) 1 i ↔ i=site k+2 :=
  Pulse.one _ _ _

theorem oddHigh (h : Read z k u) (l : u.lo=true) :
    Rule30.run (poll z k) 1 (site k+1)=(!u.hi) := by
  obtain ⟨a,b,c,_⟩ := Pulse.sites h
  change localRule (poll z k (site k+1-1)) (poll z k (site k+1)) (poll z k (site k+1+1))=_
  rw [show site k+1-1=site k by omega,show site k+1+1=site k+2 by omega,a,b,c,l]
  cases u.hi <;> cases u.dir <;> rfl

theorem changed (a : u.en=false) (l : u.lo=true) :
    (op (reverse u)).dir=(!(op u).dir) ∧ (op (reverse u)).value=(op u).value ∧
    ((op (reverse u)).value+Pulse.amount (op (reverse u)))%4=
      (((op u).value+Pulse.amount (op u))%4+2)%4 ∧ (op u).dir=(!u.dir) := by
  rcases u with ⟨p,b,d,x⟩
  revert p b d x
  decide +kernel

theorem reached (a : (exec s k).en=false) (l : (exec s k).lo=true) :
    ∃r,exec r k=reverse (exec s k) ∧
      Agree (mutation s k) (Rule30.run (poll (endless r) k) 1) (site k+↑(1:Nat)) := by
  obtain ⟨r,g,e⟩ := reachable (u:=reverse (exec s k)) (s:=s) (k:=k) rfl
  have h := infinite s k
  have f := infinite r k
  rw [e] at f
  refine ⟨r,e,?_⟩
  intro i q
  by_cases c : i=site k+2
  · subst i
    rw [mutation,Pulse.alter,put,if_pos rfl]
    exact (congrArg Bool.not (h.hold a)).trans ((changed a l).1.symm.trans (f.hold a).symm)
  rw [mutation,Pulse.alter,put,if_neg c]
  by_cases b : i=site k+1
  · subst i
    exact (oddHigh h l).trans (oddHigh f l).symm
  by_cases b : i=site k+3
  · subst i
    exact h.state.2.2.2.1.trans f.state.2.2.2.1.symm
  apply light_cone
  intro j u _
  exact clockAt g.symm k j (by omega)

theorem continueFrom (a : (exec s k).en=false) (l : (exec s k).lo=true)
    (m : Nat) (b : 0<m) :
    Has (Rule30.run (mutation s k) (12288*m-1)) (site (k+m)) 5
      (exec (reverse (exec s k)) m).bits := by
  obtain ⟨r,g,e⟩ := reached a l
  have h := copy e m (by omega)
  rwa [g] at h

theorem cause (a : (exec s k).en=false) (l : (exec s k).lo=true) :
    let z := endless s
    let j := site (k+1)
    direction z k=(!dir z k) ∧
    trial s k (j+1)=(!dir z (k+1)) ∧
    Pulse.read (trial s k) j=value z (k+1) ∧
    Pulse.written (trial s k) j=(out z (k+1)+2)%4 := by
  have h := infinite s k
  have f := infinite s (k+1)
  rw [exec] at f
  have y : Has (trial s k) (site (k+1)) 5 (op (reverse (exec s k))).bits :=
    continueFrom a l 1 (by decide)
  obtain ⟨d,b,c,t⟩ := changed a l
  obtain ⟨m,w⟩ := Pulse.operation y
  have u := (Pulse.operation f).2
  exact ⟨(h.hold a).trans (t.trans (congrArg Bool.not h.state.2.1.symm)),
    (Pulse.sites y).2.1.trans (d.trans (congrArg Bool.not f.state.2.1.symm)),
    m.trans (b.trans f.state.2.2.1.symm),
    w.trans (c.trans (congrArg (fun i=>(i+2)%4) u.symm))⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo
