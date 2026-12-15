import Rule30.ForwardLoomProbe

/-! Inverse control for one complete reference trajectory. -/
namespace Rule30.ForwardLoom.Probe
open Watched (tick tick_zero tick_next)
open Watched.Control

private theorem cancel (a b c : Bool) : localRule (localRule a b c) b c=a := by
  cases a <;> cases b <;> cases c <;> rfl

theorem advance (p : Rail) (c : Bool) (x : Nat) :
    step (build (prepare p c (x.testBit 0)) x)=build p (tick c x) := by
  funext i
  by_cases le : i≤0
  · obtain ⟨k,rfl⟩ : ∃ k : Nat,i= -↑k := ⟨(-i).toNat,by omega⟩
    rw [step,show -↑k-(1:Int)= -↑(k+1:Nat) by omega,left,left,left]
    cases k with
    | zero =>
      rw [show -↑(0:Nat)+(1:Int)=1 by decide,Watched.Control.edge]
      exact cancel _ _ _
    | succ k =>
      rw [show -↑(k+1:Nat)+(1:Int)= -↑k by omega,left]
      exact cancel _ _ _
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [Watched.Control.right,step,Watched.Control.right,
    show (1:Int)+↑j+1=1+↑(j+1:Nat) by omega,Watched.Control.right]
  cases j with
  | zero =>
    rw [show (1:Int)+↑(0:Nat)-1=0 by decide,Watched.Control.center,tick_zero]
    rfl
  | succ k =>
    rw [show (1:Int)+↑(k+1:Nat)-1=1+↑k by omega,Watched.Control.right,tick_next]

theorem first (c : Bool) (w : Bits) (x : Nat) (p : Rail) : board (c::w) x p 0=c := rfl

theorem next (c : Bool) (w : Bits) (x : Nat) (p : Rail) :
    run (board (c::w) x p) 1=board w (tick c x) p :=
  advance _ _ _

theorem follows (w : Bits) (x : Nat) (p : Rail) :
    run (board w x p) w.length=build p (Store.feed w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons,Nat.add_comm,run_add,next,ih,Store.feed]

end Rule30.ForwardLoom.Probe
