import Rule30.BobbinLogicReturnProgram

/-! A dormant program made of zeros and twos. Each counter transfer
inserts five ones before each program letter. The first three release
sweeps erase every inserted group at unchanged phases. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Transfer
open Action (rep)
open Drift (Sends Wait flat)
open Reel (ticks)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

def pad (m : Nat) (w : Tape) := w.flatMap fun i => ticks 1 (5*m)++[i]

def safe (w : Tape) := ∀i∈w,i=0 ∨ i=2

def first : Tape := [0,2,0]
def decode : Tape := first++[3,0,1,4,3,0,2]

def pulse : Tape := [2,0,0,0,2,2,0,0,2,2,0,0,2,0,0,0,2,2,0,2,0,2]

def token (b : Bool) : Tape := if b then [0] else pulse
def banks (v : Word) := v.flatMap token

theorem safe_token (b : Bool) : safe (token b) := by
  have h : (token b).all (fun i => i==0 || i==2)=true := by cases b <;> decide +kernel
  simpa [safe,List.all_eq_true] using h

theorem safe_banks (v : Word) : safe (banks v) := by
  intro i e
  obtain ⟨b,_,d⟩ := List.mem_flatMap.mp e
  exact safe_token b i d

theorem padded (m : Nat) : Sends first (ticks 1 (5*m)) first [] := by
  have h : Sends first (rep [1] 5) first [] := by apply Reel.sound;decide +kernel
  rw [ticks,Action.rep.mul]
  have f := Scale.copies h m
  have a : rep [] m=[] := by
    clear f
    induction m with
    | zero => rfl
    | succ m ih => rw [rep,ih];rfl
  rw [a] at f
  exact f

theorem unpad {w : Tape} (m : Nat) (g : safe w) :
    ∃z,Sends first (pad m w) first z ∧ Sends first w first z := by
  induction w with
  | nil => exact ⟨[],Sends.empty _,Sends.empty _⟩
  | cons i w ih =>
    obtain ⟨z,a,b⟩ := ih (fun j l => g j (List.mem_cons_of_mem _ l))
    have h : Sends first [i] first (Action.below [i] first) := by
      refine ⟨?_,rfl⟩
      rcases g i (List.mem_cons_self ..) with rfl|rfl <;> rfl
    rw [pad,List.flatMap_cons,←pad]
    exact ⟨_,((padded m).join h).join a,h.join b⟩

theorem print_token (m : Nat) (b : Bool) :
    Sends decode (pad m (token b)) decode (middle [b]) := by
  obtain ⟨z,u,v⟩ := unpad m (safe_token b)
  have j : Sends decode (token b) decode (middle [b]) := by
    apply Reel.sound
    cases b <;> decide +kernel
  simp only [Sends,decode,Action.extend,Action.below.append,u.1,u.2,v.1,v.2] at j ⊢
  exact j

theorem print_banks (m : Nat) (v : Word) :
    Sends decode (pad m (banks v)) decode (middle v) := by
  induction v with
  | nil => exact Sends.empty _
  | cons b v ih =>
    rw [banks,List.flatMap_cons,←banks,pad,List.flatMap_append,←pad,←pad]
    exact (print_token m b).join ih

def store (s : State) := banks (steer 3 s.write s.ones)

theorem run (m : Nat) (s : State) :
    Sends (decode++[3]) (pad m (store s)) (decode++[s.write]) s.ones :=
  (print_banks m (steer 3 s.write s.ones)).thenRun (Sends.row (Exact.unlock 3 s))

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Transfer
