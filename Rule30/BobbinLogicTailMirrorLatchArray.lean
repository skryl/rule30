import Rule30.BobbinLogicTailMirrorLatch

/-! An arbitrary number of live register sites can share a clock
history. The words printed between the registers at the last return
are freely programmable and independent of the stored values. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Latch
open Drift (Sends convert realizes)
open Action (act below rep)
set_option Elab.async false

def flip : Nat → Bool → Bool
  | 0,b => b
  | n+1,b => flip n (!b)

def entry (n : Nat) := rep clock n
def depart (n : Nat) := rep next n
def back (n : Nat) := rep [0,3,1] n

theorem widths (n : Nat) : (entry n).length=3*n ∧
    (depart n).length=3*n ∧ (back n).length=3*n := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    rw [entry,depart,back,rep,rep,rep,List.length_append,List.length_append,List.length_append,
      ←entry,←depart,←back,ih.1,ih.2.1,ih.2.2]
    simp [clock,next,Nat.mul_succ,Nat.add_comm]

theorem repeated (n : Nat) (b : Bool) :
    Sends (entry n) (cell b) (depart n) (cell (flip n b)) := by
  induction n generalizing b with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => exact (toggle b).thenRun (ih (!b))

theorem rotate (n : Nat) : (1:Digit)::back n=entry n++[1] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [entry,back,rep,rep,←entry,←back,List.append_assoc]
    exact congrArg (List.append clock) ih

abbrev Layout := List (Bool × Tape)

def contents (n : Nat) : Layout → Tape
  | [] => []
  | (b,v)::t => cell (flip n b)++v++contents n t

def slots (n : Nat) : Layout → Tape
  | [] => []
  | (b,v)::t => cell b++convert (depart n) (entry n) v++slots n t

def install (n : Nat) (u : Tape) (t : Layout) :=
  convert (entry n) (entry n) u++slots n t++convert (entry n) (back n) []

theorem block (n : Nat) (t : Layout) :
    Sends (entry n) (slots n t) (entry n) (contents n t) := by
  induction t with
  | nil => exact Sends.empty _
  | cons h t ih =>
    obtain ⟨b,v⟩ := h
    have e := (widths n).2.1.trans (widths n).1.symm
    exact ((repeated n b).join (realizes _ _ v e)).join ih

theorem issue (n : Nat) (u : Tape) (t : Layout) :
    Sends (entry n) (install n u t) (back n) (u++contents n t) := by
  have e := (widths n).1.trans (widths n).2.2.symm
  have g := ((realizes _ _ u rfl).join (block n t)).join (realizes _ _ [] e)
  rwa [List.append_nil] at g

theorem run (n : Nat) (u : Tape) (t : Layout) :
    turns ⟨1,install n u t⟩ (3*n)=⟨1,u++contents n t⟩ := by
  have g := issue n u t
  have h := Scale.closes (p:=1) (q:=1) (a:=install n u t) (i:=entry n)
    (by rw [g.1,rotate])
  rwa [g.2,(widths n).1] at h

/-- The final row contains a live marker at each nonempty register site. -/
theorem present (n : Nat) (b : Bool) (u v : Tape) (t : Layout) :
    (turns ⟨1,install n u ((b,v)::t)⟩ (3*n)).ones≠[] := by
  rw [run,contents]
  intro h
  have x := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).2).1
  have y := (List.append_eq_nil_iff.mp x).1
  exact (show ∀a,cell a≠[] by decide) _ y

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Latch
