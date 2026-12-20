import Rule30.BobbinLogicReturnWingsRackOrbit

/-! A finite script contains both branches at every reachable width.
The end of the script leaves the counters with empty gap words. The
state at that date, including every count, is certified. No behavior
of a surviving queue after that date is assumed. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Rack.Shift
open HiddenTile.Ivy.Fifo (Word table line)
set_option Elab.async false

def blank : Code := fun _ => []

def compile (p : CTS.Program) : Nat → Nat → Nat → Code
  | 0,_,_ => blank
  | _+1,_,0 => blank
  | k+1,t,n+1 => tag n (table p t) fun b => compile p k (t+1) (width n (table p t) b)

def registers (p : CTS.Program) (w : Word) : Nat → Data
  | 0 => fresh w
  | t+1 => step (table p t) (registers p w t)

def running (p : CTS.Program) (w : Word) (k t : Nat) :=
  deck (compile p k t (registers p w t).length) (registers p w t)

def tape (p : CTS.Program) (w : Word) (k : Nat) :=
  input (compile p k 0 w.length) w

variable (p : CTS.Program) (w : Word)

theorem correct (t : Nat) :
    valid (registers p w t) ∧ decode (registers p w t)=line p w t := by
  induction t with
  | zero => exact ⟨freshValid w,restored w⟩
  | succ t ih =>
    rw [registers,HiddenTile.Ivy.Fifo.tick,←ih.2]
    exact ⟨nextValid ih.1 _,decoded _ _⟩

theorem advanceRun (k t : Nat) :
    turns (running p w (k+1) t) 32=running p w k (t+1) := by
  have h := (correct p w t).1
  rw [running,running,registers]
  cases eq : registers p w t with
  | nil =>
    have v (n : Nat) : turns (⟨1,[]⟩ : State) n=⟨1,[]⟩ := by
      induction n with
      | zero => rfl
      | succ n ih => rw [turns,ih];rfl
    exact v _
  | cons x xs =>
    rw [eq] at h
    rw [List.length_cons,compile,tick h,step,sizes]

theorem stage (j k : Nat) :
    turns (scan 0 (tape p w (j+k))) (32*j)=running p w k j := by
  induction j generalizing k with
  | zero =>
    rw [Nat.zero_add,Nat.mul_zero,turns,tape,installed,running,registers]
    simp only [fresh,List.length_map]
  | succ j ih =>
    rw [show j+1+k=j+(k+1) by omega,Nat.mul_succ,turns.add,ih (k+1),advanceRun]

theorem binaryRun (j k : Nat) :
    let v := tape p w (j+k)
    read v (stamp v (32*j))=running p w k j := by
  dsimp only
  rw [Fifo.exact,stage]

theorem detected (j k : Nat) :
    let v := tape p w (j+k)
    (read v (stamp v (32*j))).ones=[] ↔ line p w j=[] := by
  dsimp only
  rw [binaryRun,running,empty,(correct p w j).2]

theorem exhausted (j k : Nat) (e : line p w j=[]) :
    ∃t,line source (tape p w (j+k)) t=[] := by
  rw [Fifo.halt]
  exact ⟨32*j,by rw [←Fifo.exact];exact (detected p w j k).mpr e⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Rack.Shift
