import Rule30.BobbinLogicTailEmit

/-! A sequence of conditional substitutions. The new rails around
the result are the actual highs read in the next 22 sweeps. All
instructions and their continuations are fixed before loading data. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Switch
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 20000

abbrev Op := Bool → Bool

structure Code where
  prefixWord : Tape
  suffixWord : Tape
  clock : Tape

def blank : Code := ⟨[],[],[]⟩
def finish := beat.tail++[4]

def core (c : Code) (b : Bool) (w : Data) :=
  symbol (!b) ++ c.prefixWord ++ encode w ++ c.suffixWord ++ symbol b

def machine (c : Code) (b : Bool) (w : Data) : State := ⟨4,core c b w ++ c.clock⟩

def issue (f : Op) (c : Code) (w : Data) :=
  logic (fun b => !f b) ++ write c.prefixWord ++ encode w ++ write c.suffixWord ++ logic f

def assemble (f : Op) (c : Code) : Code :=
  ⟨opening ++ logic (fun b => !f b) ++ write c.prefixWord,
   write c.suffixWord ++ logic f ++ closing,
   Drift.convert reset finish c.clock⟩

theorem issue_ok (b : Bool) (f : Op) (c : Code) (w : Data) :
    Sends (route b) (issue f c w) (route b) (core c (f b) (transform b w)) :=
  ((((logic_ok b (fun d => !f d)).join (write_ok b c.prefixWord)).join (data b w)).join
    (write_ok b c.suffixWord)).join (logic_ok b f)

theorem trace (f : Op) (c : Code) (b : Bool) (w : Data) :
    Sends beat (machine (assemble f c) b w).ones finish (machine c (f b) (transform b w)).ones := by
  have g := (issued (issue_ok b f c w)).join (Drift.realizes reset finish c.clock (by rfl))
  simpa only [machine,assemble,slot,lead,endBit,issue,core,List.append_assoc] using g

theorem advance (f : Op) (c : Code) (b : Bool) (w : Data) :
    turns (machine (assemble f c) b w) 22 = machine c (f b) (transform b w) := by
  have g := trace f c b w
  have u := Scale.closes (p:=4) (q:=4) (i:=beat) (a:=(machine (assemble f c) b w).ones)
    (by rw [g.1];rfl)
  rw [g.2] at u
  exact u

def compile : List Op → Code
  | [] => blank
  | f::fs => assemble f (compile fs)

def execute : List Op → Bool → Data → Bool × Data
  | [], b, w => (b,w)
  | f::fs, b, w => execute fs (f b) (transform b w)

theorem checkpoint (u v : List Op) (b : Bool) (w : Data) :
    turns (machine (compile (u++v)) b w) (22*u.length) =
      machine (compile v) (execute u b w).1 (execute u b w).2 := by
  induction u generalizing b w with
  | nil => rfl
  | cons f u ih =>
    rw [List.cons_append,compile,List.length_cons,Nat.mul_succ,Nat.add_comm,turns.add,
      advance,execute,ih]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Switch
