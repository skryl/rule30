import Rule30.BobbinLogicReturnReusable

/-! The two letters 1 and 2 alone suffice for dormant program storage.
After the phase change the first two active sweeps can deliver any
specified residue word and exit cursor. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Reusable
open Drift (Sends)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def switched (u : Word) := letters (u.map (!·))

theorem stage (u : Word) : send 0 (switched u)=⟨0,letters u⟩ := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [switched,List.map_cons,letters,List.map_cons,send.cons,←letters,←switched]
    cases b
    · rw [show next 0 (if !false then 2 else 1)=0 from rfl,ih];rfl
    rw [show next 0 (if !true then 2 else 1)=0 from rfl,ih];rfl

theorem idle (u : Word) : Idle (letters u) := by
  intro i e
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp e
  cases b <;> simp

def bank (b : Bool) (p q : Digit) (w : Tape) :=
  if b then letters (steer p q w) else switched (steer p q w)

def first (b : Bool) (p : Digit) : Tape := if b then [1,p] else [0,1,p]

theorem wake (b : Bool) (p q : Digit) (w : Tape) :
    Sends (first b p) (bank b p q w) (first b q) w := by
  have a := (Sends.row (step1 (steer p q w))).thenRun (Sends.row (Exact.unlock p ⟨q,w⟩))
  cases b
  · exact (Sends.row (stage _)).thenRun a
  exact a

theorem quiet (b : Bool) (p q : Digit) (w : Tape) : Idle (bank b p q w) := by
  cases b <;> exact idle _

def part (b : Bool) (p q : Digit) (x y w : Tape) :=
  bank b p q (Drift.convert x y w)

theorem deliver {b : Bool} {p q : Digit} {x y : Tape} (w : Tape) (h : x.length=y.length) :
    Sends (first b p++x) (part b p q x y w) (first b q++y) w :=
  (wake b p q _).thenRun (Drift.realizes x y w h)

theorem parked (b : Bool) (p q : Digit) (x y w : Tape) :
    Idle (part b p q x y w) := quiet b p q _

theorem present {p q : Digit} {x y w : Tape} (h : x.length=y.length) (k : p≠q) :
    part false p q x y w≠[] := by
  apply Stack.Cycle.changes (deliver w h)
  intro e
  have d := congrArg (fun z : Tape => z[2]?) e
  exact k (Option.some.inj d)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Reusable
