import Rule30.BobbinLogicTailBoundaryPulseAlarm
import Rule30.BobbinRelayRailTwinStageRenewPeriod

/-! The input cell is at site 56. The same exterior works for either
setting, and the detector reads the stationary Bobbin on this very row.
The branch into the live cycle or the draining cycle occurs in Rule 30. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace Field.Pair.BoundaryPulse.Home
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open HiddenTile
open Holly.Home.Nine (detector)

variable {x : Tape} {n d T : Nat} {i : Bobbin.Mode}

theorem repeated (h : Bobbin.Ready (Rule30.run (install x T n) T) d i) :
    ∃b p : Nat,0<p ∧ Repeats x b p := by
  let m := Bobbin.stride*Bobbin.span d
  have a : 0<m := Nat.mul_pos (by decide : 0<Bobbin.stride) (Nat.succ_pos _)
  have y : Bobbin.Ready (Rule30.run (install x T n) (T+m)) d (Bobbin.cycle i) := by
    rw [run_add]
    exact h.lap
  have r : drop (steps x (T+m)) (n+10+m)=drop (steps x T) (n+10) := by
    funext j
    have e := (y.base (-1-↑j) (by omega)).trans (h.base (-1-↑j) (by omega)).symm
    rw [install,Fir.view_run,Fir.view,Fir.view_run,Fir.view,origin] at e
    rw [drop,drop,←run_eq,←run_eq,atTime,atTime,Cascade.frame,Cascade.frame,
      show (0:Int)+↑(T+m:Nat)-↑(n+10+m+j:Nat)=↑T-↑(n+9:Nat)+(-1-↑j) by omega,
      show (0:Int)+↑T-↑(n+10+j:Nat)=↑T-↑(n+9:Nat)+(-1-↑j) by omega]
    exact e
  obtain ⟨b,p,g,_,z⟩ := Renew.periodic (by omega) a r
  exact ⟨b,p,g,z⟩

def seed (d : Nat) (a : Bool) : Tape :=
  Rec.concat (2*a.toNat).testBit 2 (Raw.load (stock d true))

def board (d : Nat) (a : Bool) := install (seed d a) 92 140

theorem pin (d : Nat) (a : Bool) (i : Int) :
    board d a i=if i=56 then a else board d false i := by
  by_cases e : i=56
  · subst i;cases a <;> rfl
  rw [if_neg e,board,board,install,install,Fir.view,Fir.view,RingScan.row,RingScan.row,
    show origin 92 140= -57 from rfl]
  split
  · rfl
  rw [seed,seed,Rec.concat,Rec.concat]
  split
  · rw [show (-(-57+i)).toNat=0 by omega]
    cases a <;> rfl
  rfl

theorem started (d : Nat) (a : Bool) :
    Bobbin.Ready (Rule30.run (board d a) 92) d (mode true (!a)) := by
  have r : drop (seed d a) 2=Raw.load (stock d true) := Rec.tail _ _ _
  obtain ⟨u,v⟩ := Raw.run (by decide) r
  rw [show seed d a (2-1)=a by cases a <;> rfl] at u
  exact launch (by decide) u v

theorem report (d : Nat) (a : Bool) (t : Nat) :
    detector.fires (Rule30.run (board d a) t) ↔ a=true ∧ dates d 92 t := by
  have r := reports (x:=seed d a) (n:=140) (T:=92) (started d a) (by decide) t
  rw [show (true ^^ !a)=a by cases a <;> rfl] at r
  exact r

theorem exterior (d : Nat) :
    ∃b p : Nat,0<p ∧ ∀a,(∀i : Int,57<i → board d a i=false) ∧
      ∀i : Int,i≤ -↑b → board d a (i-↑p)=board d false i := by
  obtain ⟨b,p,pos,t⟩ := repeated (x:=seed d false) (T:=92) (n:=140) (started d false)
  refine ⟨b,p,pos,?_⟩
  intro a
  constructor
  · intro i l
    rw [board,install,Fir.view,RingScan.row,show origin 92 140= -57 from rfl,
      if_pos (by omega)]
  intro i l
  rw [pin,if_neg (by omega),board,install,Fir.view,Fir.view,
    RingScan.row,RingScan.row,show origin 92 140= -57 from rfl,
    if_neg (by omega),if_neg (by omega),
    show (-(-57+(i-↑p))).toNat=(-(-57+i)).toNat+p by omega,t _ (by omega)]

end Field.Pair.BoundaryPulse.Home

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
