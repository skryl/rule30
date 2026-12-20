import Rule30.BobbinLogicTailMirrorCarry

/-! Install each instruction once around the same population.
The two control words for one instruction need only its opcode and
the elapsed sweep count. No future bank value enters the compiler. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry
open Drift (Sends flat convert realizes)
set_option Elab.async false

def ticks (o : Op) := (path o).length

def elapsed : List Op → Nat
  | [] => 0
  | o::t => ticks o+elapsed t

def execute (r : Bank) : List Op → Bank
  | [] => r
  | o::t => execute (step o r) t

def west (n : Nat) (o : Op) := convert (flat (n+ticks o)) (flat n++path o) []
def east (n : Nat) (o : Op) := convert (flat n++out o) (flat (n+ticks o)) (gift o)
def insert (n : Nat) (o : Op) (w : Tape) := west n o++w++east n o

def pack (n : Nat) (w : Tape) : List Op → Tape
  | [] => w
  | o::t => pack (n+ticks o) (insert n o w) t

def board (r : Bank) (t : List Op) := pack 0 r.data t

theorem entry (n : Nat) (o : Op) :
    Sends (flat (n+ticks o)) (west n o) (flat n++path o) [] :=
  realizes _ _ _ (by simp [flat,ticks])

theorem leave (n : Nat) (o : Op) :
    Sends (flat n++out o) (east n o) (flat (n+ticks o)) (gift o) :=
  realizes _ _ _ (by simp [flat,ticks,sameSize])

theorem add {n : Nat} {w : Tape} {r : Bank}
    (h : Sends (flat n) w (flat n) r.data) (o : Op) :
    Sends (flat (n+ticks o)) (insert n o w) (flat (n+ticks o)) (step o r).data := by
  have a := ((entry n o).join (h.thenRun (compute o r))).join (leave n o)
  simpa only [insert,List.nil_append,restore] using a

theorem assemble {n : Nat} {w : Tape} {r : Bank}
    (h : Sends (flat n) w (flat n) r.data) (t : List Op) :
    Sends (flat (n+elapsed t)) (pack n w t) (flat (n+elapsed t)) (execute r t).data := by
  induction t generalizing n w r with
  | nil => exact h
  | cons o t ih =>
    rw [elapsed,←Nat.add_assoc,pack,execute]
    exact ih (add h o)

theorem complete (r : Bank) (t : List Op) :
    Sends (flat (elapsed t)) (board r t) (flat (elapsed t)) (execute r t).data := by
  have k : Sends (flat 0) r.data (flat 0) r.data := ⟨rfl,rfl⟩
  simpa only [Nat.zero_add,board] using assemble k t

theorem run (r : Bank) (t : List Op) :
    turns ⟨4,board r t⟩ (elapsed t)=⟨4,(execute r t).data⟩ := by
  have h := complete r t
  rw [Spool.held h.1]
  exact congrArg (State.mk 4) h.2

def input (r : Bank) (t : List Op) := Energy.literal 4 (board r t)

theorem binary (r : Bank) (t : List Op) :
    let x := input r t
    read x (stamp x (elapsed t))=⟨4,(execute r t).data⟩ := by
  dsimp only
  rw [Fifo.exact,input,Energy.install,run]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry
