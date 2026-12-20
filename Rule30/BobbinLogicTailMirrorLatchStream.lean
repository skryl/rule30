import Rule30.BobbinLogicTailMirrorLatchInstruction

/-! A finite list of independent commands can write the very same
unbounded population, starting from any natural number. Each high
present at the start of a command survives that command. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Latch.Counter
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends flat)
set_option Elab.async false

def firstSide : Nat → Word → Tape
  | _,[] => []
  | n,b::t => firstSide (n+1) t++left n b

def lastSide : Nat → Word → Tape
  | _,[] => []
  | n,b::t => right n b++lastSide (n+1) t

def schedule (t : Word) := t.flatMap history
def total (n : Nat) (t : Word) := n+2*(t.filter id).length
def board (n : Nat) (t : Word) := firstSide 0 t++register n++lastSide 0 t

theorem extend {p x q : Tape} (h : Sends p x q []) (z : Tape) :
    Sends (p++z) x (q++z) [] := h.thenRun (Sends.empty z)

theorem firstRun (n : Nat) (t : Word) :
    Sends (pad (n+t.length)) (firstSide n t) (pad n++schedule t) [] := by
  induction t generalizing n with
  | nil => rw [firstSide,schedule,List.flatMap_nil,List.append_nil];exact Sends.empty _
  | cons b t ih =>
    have g := (ih (n+1)).join (extend (leftCommand n b) (schedule t))
    rw [List.length_cons,show n+(t.length+1)=n+1+t.length by omega,
        firstSide,schedule,List.flatMap_cons,←schedule,←List.append_assoc]
    exact g

theorem lastRun (n : Nat) (t : Word) :
    Sends (pad n++schedule t) (lastSide n t) (pad (n+t.length)) [] := by
  induction t generalizing n with
  | nil => rw [lastSide,schedule,List.flatMap_nil,List.append_nil];exact Sends.empty _
  | cons b t ih =>
    have g := (extend (rightCommand n b) (schedule t)).join (ih (n+1))
    rw [List.length_cons,show n+(t.length+1)=n+1+t.length by omega,
        lastSide,schedule,List.flatMap_cons,←schedule,←List.append_assoc]
    exact g

theorem totalCons (n : Nat) (b : Bool) (t : Word) :
    total n (b::t)=total (plus b n) t := by
  cases b <;> simp [total,plus] <;> omega

theorem shared (n : Nat) (t : Word) :
    Sends (schedule t) (register n) (schedule t) (register (total n t)) := by
  induction t generalizing n with
  | nil => simp [total,schedule];exact ⟨rfl,rfl⟩
  | cons b t ih =>
    rw [schedule,List.flatMap_cons,totalCons]
    exact (count b n).thenRun (ih _)

theorem complete (n : Nat) (t : Word) :
    Sends (pad t.length) (board n t) (pad t.length) (register (total n t)) := by
  have l := firstRun 0 t
  have r := lastRun 0 t
  rw [Nat.zero_add,show pad 0=[] by rfl,List.nil_append] at l r
  simpa [board] using (l.join (shared n t)).join r

theorem run (n : Nat) (t : Word) :
    turns ⟨4,board n t⟩ (20*t.length)=⟨4,register (total n t)⟩ := by
  have e := complete n t
  rw [Spool.held e.1]
  exact congrArg (State.mk 4) e.2

def input (n : Nat) (t : Word) := Energy.literal 4 (board n t)

theorem binary (n : Nat) (t : Word) :
    let x := input n t
    read x (stamp x (20*t.length))=⟨4,register (total n t)⟩ := by
  dsimp only
  rw [Fifo.exact,input,Energy.install]
  exact run n t

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Latch.Counter
