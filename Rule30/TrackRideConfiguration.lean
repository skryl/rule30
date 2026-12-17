import Rule30.TrackRidePhase

/-! A simultaneous raw read includes both the current phase and
every tape bit. The measured configuration evolves by Code.pass,
with no phase, tape, or command count carried over by the reader. -/
namespace Rule30.TrackRide
open DoubleRelay.Bobbin
open TrackBrake (clock phase)
open TrackGraft (machine payload table)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000

def observe (x : Row) (d n j : Nat) : CTS.Config (Weave.program table) :=
  ⟨Weave.slot (x (flag d j)),records x d n j⟩
def config (x : Row) (d n j : Nat) := observe (run x (date d j)) d n j

variable {x : Row} {d k j : Nat} {w u : Word} {b : Bool}

theorem read_phase (g : machine.state (false,w) k=(b,u)) (y : Bool) :
    (Code.epoch (source w) (2*k+y.toNat)).phase=Weave.slot b := by
  cases y
  · rw [Bool.toNat_false,Nat.add_zero,reached g];rfl
  rw [Bool.toNat_true,Code.epoch,reached g,Weave.first];rfl

theorem leading (l : w.length=2^d*3) (q : j<boundary d) :
    (Code.epoch (source w) j).phase=Weave.slot (indicator (row d w) d j) := by
  rw [early_flag l q]
  by_cases t : 2*d+2≤j
  · rw [decide_eq_true t]
    rcases show j=2*(d+1) ∨ j=2*(d+1)+1 ∨ j=2*(d+2) by unfold boundary at q;omega with e|e|e
    · rw [e];exact read_phase (paired l) false
    · rw [e];exact read_phase (paired l) true
    rw [e];exact read_phase (result l) false
  rw [decide_eq_false t]
  have g := TrackBrake.down payload l (show j/2≤d by omega)
  rcases show j=2*(j/2) ∨ j=2*(j/2)+1 by omega with e|e
  · rw [e];exact read_phase g false
  rw [e];exact read_phase g true

theorem contact_phase (l : w.length=2^d*3) :
    (Code.epoch (source w) (boundary d)).phase=
        Weave.slot (indicator (row d w) d (boundary d)) ∧
    (Code.epoch (source w) (boundary d+1)).phase=
        Weave.slot (indicator (row d w) d (boundary d+1)) := by
  have a := (line d w).flags
  constructor
  · rw [indicator,flag,if_neg (by omega),if_pos (by unfold phase boundary;simp),
      date,if_neg (by omega),Nat.sub_self,Nat.mul_zero,Nat.add_zero,
      show (-3:Int)+↑(0/2:Nat)+1= -2 by decide,a.1,
      show boundary d=2*(d+2)+1 by unfold boundary;omega]
    exact read_phase (result l) true
  rw [indicator,flag,if_neg (by omega),if_neg (by unfold phase boundary;simp;omega),
    date,if_neg (by omega),show boundary d+1-boundary d=1 by omega,
    show (-3:Int)+↑(1/2:Nat)+10=7 by decide,show 5*1=5 by decide,
    run_add _ (pivot d),a.2,show boundary d+1=2*(d+3+0) by unfold boundary;omega]
  have h := recurrent l 0
  cases b : letter w (index d) <;> rw [b] at h
  · exact read_phase (b:=false) (u:=[]) h false
  exact read_phase (b:=true) (u:=[false,true]) h false

theorem late_phase (l : w.length=2^d*3) (b : letter w (index d)=true) (n : Nat) :
    let y := boundary d+2*n
    (0<n → (Code.epoch (source w) y).phase=Weave.slot (indicator (row d w) d y)) ∧
    (Code.epoch (source w) (y+1)).phase=Weave.slot (indicator (row d w) d (y+1)) := by
  have a := (line d w).ready
  rw [b] at a
  have z := causal_flag (a.travel n)
  dsimp only [phase_transfer] at z
  have r (m : Nat) : machine.state (false,w) (d+3+m)=(true,[false,true]) := by
    rw [recurrent l,b];rfl
  dsimp only
  constructor
  · intro u
    rw [indicator,flag,if_neg (by omega),if_pos (by unfold phase boundary;simp),
      show (boundary d+2*n-boundary d)/2=n by omega,(after d n).1,run_add _ (pivot d),
      z.1,show boundary d+2*n=2*(d+3+(n-1))+1 by unfold boundary;omega]
    exact read_phase (r (n-1)) true
  rw [indicator,flag,if_neg (by omega),if_neg (by unfold phase boundary;simp;omega),
    show (boundary d+2*n+1-boundary d)/2=n by omega,(after d n).2,run_add _ (pivot d+10*n),
    run_add _ (pivot d),z.2.1,show boundary d+2*n+1=2*(d+3+n) by unfold boundary;omega]
  exact read_phase (r n) false

theorem correct_phase (l : w.length=2^d*3) (a : j≤2*d+6 ∨ letter w (index d)=true) :
    (Code.epoch (source w) j).phase=Weave.slot (indicator (install.row w) d j) := by
  rw [material l]
  by_cases g : j<boundary d
  · exact leading l g
  by_cases h : j=boundary d
  · rw [h];exact (contact_phase l).1
  by_cases i : j=boundary d+1
  · rw [i];exact (contact_phase l).2
  have u : boundary d+1<j := by omega
  have q := a.resolve_left (by unfold boundary at u;omega)
  let n := (j-boundary d)/2
  rcases show j=boundary d+2*n ∨ j=boundary d+2*n+1 by unfold n;omega with z|z
  · rw [z];exact (late_phase l q n).1 (by omega)
  rw [z];exact (late_phase l q n).2

theorem configuration (l : w.length=2^d*3) (a : j≤2*d+6 ∨ letter w (index d)=true) :
    config (install.row w) d w.length j=Code.epoch (source w) j := by
  change (⟨Weave.slot (indicator (install.row w) d j),snapshot (install.row w) d w.length j⟩ :
    CTS.Config (Weave.program table))=_
  rw [←correct_phase l a,generations l a]

theorem transition (l : w.length=2^d*3) (a : j<2*d+6 ∨ letter w (index d)=true) :
    let C := config (install.row w) d w.length
    C (j+1)=Code.pass (C j) := by
  dsimp only
  rw [configuration l (j:=j+1) (a.imp_left (by omega)),configuration l (j:=j) (a.imp_left (by omega)),Code.epoch]

end Rule30.TrackRide
