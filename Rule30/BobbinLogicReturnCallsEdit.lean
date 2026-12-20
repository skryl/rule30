import Rule30.BobbinLogicReturnCallsMemory

/-! A parallel edit replaces any selected positions by arbitrary
finite strings. It can insert, delete or overwrite without reading
the old values. Other sites retain their own data. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Memory
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends)
open Cell (bit)
set_option Elab.async false

abbrev Edits := Nat → Option Word

def advance {α : Type} (f : Nat → α) : Nat → α := fun i => f (i+1)

def output (e : Option Word) (b : Bool) : Word := e.getD [b]

def applyAll (c : Edits) : Word → Word
  | [] => []
  | b::xs => output (c 0) b++applyAll (advance c) xs

def width (e : Option Word) : Nat := e.elim 1 List.length
def skip (n : Nat) (f : Code) : Code := fun i => f (i+n)

def emit (f : Code) : Word → Tape
  | [] => []
  | d::xs => f 0++bit d++emit (tail f) xs

theorem split (u v : Word) (f : Code) :
    row f (u++v)=emit f u++row (skip u.length f) v := by
  induction u generalizing f with
  | nil => rfl
  | cons d u ih =>
    rw [List.cons_append,row,ih,emit,List.append_assoc (f 0++bit d),List.length_cons]
    rfl

def route : Option Word → Tape
  | none => List.replicate 38 1
  | some _ => [3]++Scale.erase

def placed (f : Code) : Option Word → Tape
  | none => f 0
  | some u => emit f u

def residue (b : Bool) : Option Word → Tape
  | none => bit b
  | some _ => []

theorem preserved (e : Option Word) (b : Bool) :
    Sends (route e) (bit b) (route e) (residue b e) := by
  cases b
  · cases e <;> exact Sends.empty _
  cases e
  · apply Reel.sound
    decide +kernel
  have h : Sends [3] [2] [3] [4] := ⟨rfl,rfl⟩
  have a : Sends Scale.erase [4] Scale.erase [] := Scale.eraseOne
  exact h.thenRun a

theorem wrote (f : Code) (e : Option Word) (b : Bool) (xs : Word) :
    placed f e++residue b e++row (skip (width e) f) xs =
      row f (output e b++xs) := by
  cases e with
  | none => rfl
  | some w =>
    rw [placed,residue,List.append_nil]
    exact (split w xs f).symm

def flat : Tape := List.replicate 38 0

theorem size (e : Option Word) : (route e).length=38 := by cases e <;> rfl

def edit (p : Tape) : Nat → Edits → Code → Code
  | 0,_,f => place (Drift.convert p flat (f 0)) (fun _ => [])
  | n+1,c,f => place (Drift.convert p (route (c 0)) (placed f (c 0)))
      (edit (route (c 0)) n (advance c) (skip (width (c 0)) f))

theorem changes (p : Tape) (h : p.length=38) (xs : Word) (c : Edits) (f : Code) :
    Sends p (row (edit p xs.length c f) xs) flat (row f (applyAll c xs)) := by
  induction xs generalizing p c f with
  | nil => exact Drift.realizes p flat (f 0) h
  | cons b xs ih =>
    have a := Drift.realizes p (route (c 0)) (placed f (c 0)) (h.trans (size _).symm)
    have g := ih _ (size (c 0)) (advance c) (skip (width (c 0)) f)
    have y := (a.join (preserved (c 0) b)).join g
    rw [wrote] at y
    exact y

theorem parallel (xs : Word) (c : Edits) (f : Code) :
    turns (load (edit flat xs.length c f) xs) 38=load f (applyAll c xs) := by
  have g := changes flat rfl xs c f
  have a := Scale.closes (i:=flat) (p:=0) (q:=0) (a:=row (edit flat xs.length c f) xs)
    (by rw [g.1];rfl)
  rw [g.2] at a
  exact a

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Memory
