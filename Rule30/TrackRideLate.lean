import Rule30.TrackRideRun

/-! Agreement at every generation through the first empty tape.
After a live launch there is no bound on the generation or the
number of returns to the register in this same orbit. -/
namespace Rule30.TrackRide
open DoubleRelay.Bobbin
open TrackBrake (clock phase trim)
open TrackGraft (code machine)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000

variable {d j : Nat} {w : Word}

theorem handoff (l : w.length=2^d*3) :
    snapshot (row d w) d w.length (boundary d)=(Code.epoch (source w) (boundary d)).tape ∧
    snapshot (row d w) d w.length (boundary d+1)=(Code.epoch (source w) (boundary d+1)).tape := by
  have a := (line d w).initial_records
  dsimp only at a
  have y := high_epoch (result l) true
  rw [show 2*(d+2)+true.toNat=boundary d by unfold boundary;simp;omega] at y
  have x := recurrent l 0
  have z := Weave.at_round machine.compile (false,w) (d+3+0)
  rw [Weave.Machine.simulated,x,←start,show 2*(d+3+0)=boundary d+1 by unfold boundary;omega] at z
  constructor
  · rw [snapshot,records,if_neg (by unfold boundary;omega),if_neg (by unfold boundary;omega),
      if_neg (by unfold boundary;omega),if_pos rfl,date,if_neg (by omega),Nat.sub_self,
      Nat.mul_zero,Nat.add_zero,a.1,y]
    cases letter w (index d) <;> rfl
  rw [snapshot,records,if_neg (by unfold boundary;omega),if_neg (by unfold boundary;omega),
    if_neg (by unfold boundary;omega),if_neg (by omega),
    if_neg (by unfold phase boundary;simp;omega),
    show (boundary d+1-boundary d)/2=0 by omega,Int.natCast_zero,Int.add_zero,date,
    if_neg (by omega),show 5*(boundary d+1-boundary d)=5 by omega,run_add _ (pivot d),a.2,z]
  cases letter w (index d) <;> rfl

theorem rolling (l : w.length=2^d*3) (q : letter w (index d)=true) (n : Nat) :
    let j := boundary d+2*n
    (n>0 → snapshot (row d w) d w.length j=(Code.epoch (source w) j).tape) ∧
    snapshot (row d w) d w.length (j+1)=(Code.epoch (source w) (j+1)).tape := by
  have a := (line d w).ready
  rw [q] at a
  have r := live_pair a n
  dsimp only at r ⊢
  have e (k : Nat) : machine.state (false,w) (d+3+k)=(true,[false,true]) := by
    rw [recurrent l,q];rfl
  constructor
  · intro u
    have m := high_epoch (e (n-1)) true
    rw [show 2*(d+3+(n-1))+true.toNat=boundary d+2*n by unfold boundary;simp;omega] at m
    rw [snapshot,records,if_neg (by unfold boundary;omega),if_neg (by unfold boundary;omega),
      if_neg (by unfold boundary;omega),if_neg (by omega),if_pos (by unfold phase boundary;simp),
      show (boundary d+2*n-boundary d)/2=n by omega,(after d n).1,run_add _ (pivot d),r.1,m]
    rfl
  have m := high_epoch (e n) false
  rw [show 2*(d+3+n)+false.toNat=boundary d+2*n+1 by unfold boundary;simp;omega] at m
  rw [snapshot,records,if_neg (by unfold boundary;omega),if_neg (by unfold boundary;omega),
    if_neg (by unfold boundary;omega),if_neg (by omega),if_neg (by unfold phase boundary;simp;omega),
    show (boundary d+2*n+1-boundary d)/2=n by omega,(after d n).2,
    run_add _ (pivot d+10*n),run_add _ (pivot d),r.2.1,m]
  rfl

theorem generations (l : w.length=2^d*3) (a : j≤2*d+6 ∨ letter w (index d)=true) :
    snapshot (install.row w) d w.length j=(Code.epoch (source w) j).tape := by
  rw [material l]
  by_cases e : j≤2*d+2
  · exact phase0 l e
  by_cases f : j=2*d+3
  · rw [f];exact (switched l).1
  by_cases g : j=2*d+4
  · rw [g];exact (switched l).2
  by_cases h : j=boundary d
  · rw [h];exact (handoff l).1
  by_cases i : j=boundary d+1
  · rw [i];exact (handoff l).2
  have u : boundary d+1<j := by unfold boundary at *;omega
  have q := a.resolve_left (by unfold boundary at u;omega)
  let n := (j-boundary d)/2
  rcases show j=boundary d+2*n ∨ j=boundary d+2*n+1 by unfold n;omega with z|z
  · rw [z];exact (rolling l q n).1 (by omega)
  rw [z];exact (rolling l q n).2

end Rule30.TrackRide
