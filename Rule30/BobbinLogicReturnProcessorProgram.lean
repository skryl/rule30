import Rule30.BobbinLogicReturnProcessorGate

/-! A circuit writes one packet per internal gate. The reverse pass
uses the intact earlier operands to erase each packet and move it
into its closing position. The result has already reached the end. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query.Processor
open Frame
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def store (b : Bool) : Tape :=
  if b then [1,0,0,0,2,0,0,0,2,2,2,2,1,1,1] else []
def erase (b : Bool) : Tape :=
  if b then [4,2,2,2,2,1,0,0,0,1,1,1,1] else []
def rest : Tape := [4,1,4,1,0,1,4,4,4,0,0,4,4,1,0,3,3,1,2,1,1,4,0,0,0,3,3]
def reset (b : Bool) := erase b ++ rest
def resultCode (b : Bool) : Tape := if b then [3,3,3] else [3,3]

theorem stored (b : Bool) : Emits [wait false] (store b) [wait b] [] := by
  apply once _ (Nat.zero_le _)
  apply Reel.sound
  cases b <;> decide +kernel

theorem restored (b : Bool) : Emits [wait b] (reset b) [done] [] := by
  apply once _ (Nat.zero_le _)
  apply Reel.sound
  cases b <;> decide +kernel

def eval (xs : List Bool) (last : Inst) : List Inst → Bool
  | [] => last.eval xs
  | a::cs => eval (xs++[a.eval xs]) last cs

def build (out : Bool → Tape) (n : Nat) (last : Inst) : List Inst → Tape
  | [] => last.page n out
  | a::cs => a.page n store ++ build out (n+1) last cs ++ a.page n reset

def compile := build resultCode

theorem forward (a : Inst) (xs : List Bool) (n : Nat) (l : xs.length=n) :
    Emits (request xs++blank 1) (a.page n store) (request (xs++[a.eval xs])) [] := by
  rw [request_add]
  exact (a.read store l).serial (stored _)

theorem backward (a : Inst) (xs : List Bool) (n : Nat) (l : xs.length=n) :
    Emits (request (xs++[a.eval xs])) (a.page n reset) (request xs++spent 1) [] := by
  rw [request_add]
  exact (a.read reset l).serial (restored _)

theorem execute (out : Bool → Tape) (n : Nat) (xs : List Bool) (last : Inst) (cs : List Inst)
    (l : xs.length=n) :
    Emits (request xs++blank cs.length) (build out n last cs) (request xs++spent cs.length)
      (out (eval xs last cs)) := by
  induction cs generalizing xs n with
  | nil =>
    rw [List.length_nil,show blank 0=[] by rfl,show spent 0=[] by rfl,List.append_nil]
    exact last.read out l
  | cons a cs ih =>
    have s := (forward a xs n l).serial (idle (blank cs.length))
    have t := (backward a xs n l).serial (idle (spent cs.length))
    have r := ih (n+1) (xs++[a.eval xs]) (by simp [l])
    have g := (s.join r).join t
    rw [List.nil_append,List.append_nil,List.append_assoc,List.append_assoc (request xs)
        (spent 1)] at g
    rw [List.length_cons,blank_one,spent_one]
    exact g

theorem running (last : Inst) (cs : List Inst) :
    Emits (blank cs.length) (compile 0 last cs) (spent cs.length)
      (resultCode (eval [] last cs)) :=
  execute resultCode 0 [] last cs rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query.Processor
