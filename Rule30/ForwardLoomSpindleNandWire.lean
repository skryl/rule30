import Rule30.ForwardLoomSpindleNand

/-! Seven quiet instructions for each of the first two record
shifts. Thereafter, one table and the same fixed sensor forever. -/
namespace Rule30.ForwardLoom.Spindle.Nand
open HiddenTile.Holly (Phase cost)
open HiddenTile.Holly.Home.Nine
open Bobbin (stride)

def extra : Nat → Op
  | 11 => ⟨false,[],[2,0,0],by decide⟩
  | 26 => ⟨true,[0,2],[],by decide⟩
  | i => Retry.cmd i

def tail : Feed := fun n => extra [5,20,11,2,26,16,2][n]!
def stage (k : Nat) : Feed := if k<2 then wire .pair else tail
def control : Feed := fun n => stage (n/7) (n%7)
def Loaded (x : Row) (a b : Bool) := Aligned x control 0 (code (pending a b))
def board (a b : Bool) := place (supply control 0) (code (pending a b))

theorem starts (a b : Bool) : Loaded (board a b) a b := HiddenTile.Holly.Home.Nine.initial _ _ _

theorem repeats : Repeats control 14 7 := by
  refine ⟨by decide,fun n l => ?_⟩
  rw [control,control,stage,stage,if_neg (by omega),if_neg (by omega),
      show (n+7)%7=n%7 by omega]

theorem common : ∃e : Encoding,∀a b,Loaded (e.row (List.replicate (code (pending a b)).val false)) a b := by
  obtain ⟨w,d,q,_,h⟩ := recurring repeats
  refine ⟨install control w d q,fun a b => ?_⟩
  have z := h (List.replicate (code (pending a b)).val false)
  rwa [reads] at z

theorem loopStep (r : Rest) : state tail 0 (encode r) 7=encode (advance r) := by
  cases r <;> decide +kernel

theorem transition (a b : Bool) (k : Nat) :
    state (stage k) 0 (value a b k) 7=value a b (k+1) := by
  match k with
  | 0 => rw [stage,if_pos (by decide),value,action,value];rfl
  | 1 =>
    rw [stage,if_pos (by decide),value,action,value,path,(started _ _).1]
    rfl
  | k+2 =>
    rw [stage,if_neg (by omega),value,loopStep,
      show k+2+1=k+1+2 by omega,value,path]

theorem block (a b : Bool) (k : Nat) :
    state control (7*k) (value a b k) 7=value a b (k+1) := by
  have e (n : Nat) (l : n≤7) :
      state control (7*k) (value a b k) n=state (stage k) 0 (value a b k) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [state,state,ih (by omega),control,
        show (7*k+n)/7=k by omega,show (7*k+n)%7=n by omega,Nat.zero_add]
  exact (e 7 (by decide)).trans (transition _ _ _)

theorem computed (a b : Bool) (k : Nat) :
    state control 0 (code (pending a b)) (7*k)=value a b k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,Program.combine,Nat.zero_add,ih,block]

variable {x : Row} {a b : Bool}

theorem Loaded.after (g : Loaded x a b) (k : Nat) :
    Aligned (run x (stride*k)) control (7*k) (value a b k) := by
  have q := Aligned.after g (7*k)
  rwa [orbit,period,Nat.zero_add,computed,
    show 12287*(7*k)=stride*k by unfold stride;omega] at q

theorem quiet {n : Nat} (q : n%7≠0) : cost (control n).pre<5 := by
  have l : ∀j : Fin 7,j.val≠0 → cost (tail j.val).pre<5 := by decide +kernel
  unfold control stage
  split
  · exact Spindle.quiet (fun _ => .pair) q
  exact l ⟨n%7,by omega⟩ q

theorem tests (a b : Bool) (k : Nat) :
    active (control (7*k)) (value a b k) ↔ value a b k=4 := by
  rw [control,stage,show 7*k/7=k by omega,show 7*k%7=0 by omega]
  split
  · rename_i z
    have h : k=0 ∨ k=1 := by omega
    rcases h with rfl|rfl <;> cases a <;> cases b <;> decide +kernel
  exact mark _

end Rule30.ForwardLoom.Spindle.Nand
