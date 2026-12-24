import Rule30.BobbinLogicReturnCyclerTwinPulseFork
import Rule30.BobbinLogicReturnCyclerTwinPulseReload

/-! The data bank is a prefix of one periodic word. Its cells are
identical for both choices of the seven-sweep branch. It restores a
complete Reload frame, including the full compensating train. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse.Fork
open Action (rep)
open HiddenTile.Ivy.Fifo (Word line)
open Reload (armed frame gate token)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

/-- Insert four ones with rear phase 1. Six shifts advance the
rear by one, also restoring the phase for the following link. -/
def link (q : Digit) : Tape :=
  Drift.shifts (distance q 1) ++ [1,1,1,1] ++ Drift.shifts (6-distance q 1)

theorem sendLink (q : Digit) : send q (link q)=⟨q+1,token⟩ := by
  decide +revert +kernel

def train : Nat → Tape
  | 0 => []
  | k+1 => train k ++ link (1+phase k)

theorem carried (k : Nat) : send 1 (train k)=⟨1+phase k,rep token k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [train,send.append,ih]
    change pre (rep token k) (send (1+phase k) (link (1+phase k)))=_
    rw [sendLink,pre,rep.back,phase.add,
      show ∀d : Digit,1+d+1=1+(d+1) by decide]

theorem periodic (k : Nat) : train (5+k)=train 5 ++ train k := by
  induction k with
  | zero => exact (List.append_nil _).symm
  | succ k ih =>
    rw [Nat.add_succ,train,ih,
      show phase (5+k)=phase k from Fin.ext (show (5+k)%5=k%5 by omega),
      List.append_assoc]
    rfl

theorem width (k : Nat) : ((train k).flatMap joint).length=274*k := by
  have h : ∀q : Digit,((link q).flatMap joint).length=274 := by decide +kernel
  induction k with
  | zero => rfl
  | succ k ih => rw [train,List.flatMap_append,List.length_append,h,ih,Nat.mul_succ]

def arms (v : Bool → Tape) (b : Bool) : State := ⟨1,v b⟩
def input (v : Bool → Tape) (k : Nat) (b : Bool) :=
  literal (arms v) (train k) b

theorem size (v : Bool → Tape) (k : Nat) (b : Bool) :
    (input v k b).length=(input v 0 false).length + 1370*k := by
  rw [input,fixed,input,fixed,bundle,bundle,List.length_append,List.length_append,
    List.length_append,List.length_append,width,width]
  omega

theorem resume (v : Bool → Tape) (k : Nat) (b : Bool) (n : Nat) :
    let x := input v k b
    read x (stamp x (8+n))=turns (frame k (v b)) n := by
  have h := run (arms v) (train k) b n
  dsimp only [arms,issue] at h
  rw [carried] at h
  exact h

theorem drain (v : Bool → Tape) (k : Nat) (b : Bool) :
    (∃t,line source (input v k b) t=[]) ↔ drains (frame k (v b)) := by
  have h := empties (arms v) (train k) b
  dsimp only [arms,issue] at h
  rw [carried] at h
  exact h

/-- The first bit selects one operand pair and a continuation.
The independent count selects the member of that pair. -/
theorem cascade (v : Bool → Tape) (x : Bool → Reload.Pair) {k : Nat} {a : Bool}
    (h : armed k a) (b : Bool) (n : Nat) :
    let w := input (fun i => gate (x i) (v i)) k b
    read w (stamp w (13+n))=turns (frame (x b a) (v b)) n := by
  dsimp only
  rw [show 13+n=8+(5+n) by omega,resume,turns.add,Reload.reload h]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse.Fork
