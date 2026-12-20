import Rule30.BobbinLogicReturnCallsShift

/-! An arbitrary cyclic tag system, installed once for a finite
horizon. The generator inspects the source program and tape length
only. Both possible continuations are present at each request. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Memory.Shift
open HiddenTile.Ivy.Fifo (Word table line takeOne)
open Cell (bit)
set_option Elab.async false

def blank : Code := fun _ => []
def stop : Nat → Code
  | 0 => blank
  | _+1 => place [0] blank

def length (n : Nat) (w : Word) (b : Bool) := if b then n+w.length else n

theorem size (ys w : Word) (b : Bool) :
    (takeOne w (b::ys)).length=length ys.length w b := by
  cases b <;> simp [takeOne,length]

def build (p : CTS.Program) : Nat → Nat → Nat → Code
  | 0,_,n => stop n
  | _+1,_,0 => blank
  | k+1,t,n+1 => tag n (table p t) fun b => build p k (t+1) (length n (table p t) b)

def state (p : CTS.Program) (k t : Nat) (w : Word) :=
  load (build p k t w.length) w

def tape (p : CTS.Program) (k : Nat) (w : Word) :=
  literal (build p k 0 w.length) w

theorem empty (p : CTS.Program) (k t : Nat) :
    state p k t []=⟨0,[]⟩ := by cases k <;> rfl

theorem dead (n : Nat) : turns ⟨0,[]⟩ n=⟨0,[]⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [turns,ih];rfl

theorem instruction (p : CTS.Program) (k t : Nat) (w : Word) :
    turns (state p (k+1) t w) 12=state p k (t+1) (takeOne (table p t) w) := by
  cases w with
  | nil => rw [takeOne,empty,dead,empty]
  | cons b ys =>
    rw [state,List.length_cons,build,tick,state,size]

theorem stage (p : CTS.Program) (w : Word) (j k : Nat) :
    turns (scan 0 (tape p (j+k) w)) (12*j)=state p k j (line p w j) := by
  induction j generalizing k with
  | zero =>
    rw [Nat.zero_add,tape,installed]
    rfl
  | succ j ih =>
    rw [show j+1+k=j+(k+1) by omega,Nat.mul_succ,turns.add,ih (k+1),instruction,HiddenTile.Ivy.Fifo.tick]

theorem binary (p : CTS.Program) (w : Word) (j k : Nat) :
    let v := tape p (j+k) w
    Fifo.read v (stamp v (12*j))=state p k j (line p w j) := by
  dsimp only
  rw [Fifo.exact,stage]

theorem unused (w : Word) : Idle (row blank w) := by
  induction w with
  | nil => simp [Idle,row,blank]
  | cons b w ih =>
    exact (show Idle (bit b) by cases b <;> simp [bit,Idle]).append ih

theorem stopped (p : CTS.Program) (t : Nat) (w : Word) :
    drains (state p 0 t w) ↔ w=[] := by
  cases w with
  | nil => exact iff_of_true ⟨0,rfl⟩ rfl
  | cons b w =>
    have i := ((show Idle [0] by simp [Idle]).append
      (show Idle (bit b) by cases b <;> simp [bit,Idle])).append (unused w)
    exact iff_of_false (Latch.forever i (show [0]++bit b++row blank w≠[] by simp)) (by simp)

theorem bounded (p : CTS.Program) (w : Word) (k : Nat) :
    (∃t,line source (tape p k w) t=[]) ↔ line p w k=[] := by
  have h := stage p w k 0
  rw [Nat.add_zero] at h
  rw [Fifo.halt,Depth.drop _ (12*k),h,stopped]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Memory.Shift
