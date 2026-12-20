import Rule30.BlockFactor

/-!
Each nonlinear Boolean function of two variables has one exceptional
corner in its truth table. The exceptional value may be high or low.
This gives eight nonlinear elementary rules permutive in the left
input, with eight more by spatial reflection.
-/
namespace Rule30.Coarse
open Arithmetic (Tape Transform Signal Agree Unitriangular iterate iterate_add)
open BlockTrace (Local Blind SameAt window)
open Controlled (put put_here put_other)

variable {α : Type} {m n p t i j k : Nat} {d : Tape → α} {x y z : Tape}

structure Corner where
  u : Bool
  v : Bool
  c : Bool
  deriving DecidableEq, Repr

variable (g : Corner)

def gate (a b : Bool) : Bool :=
  g.c ^^ ((a == g.u) && (b == g.v))

theorem left_diff (a b : Bool) :
    (gate g a b ^^ gate g (!a) b) = (b == g.v) := by
  rcases g with ⟨u,v,c⟩
  cases a <;> cases b <;> cases u <;> cases v <;> cases c <;> rfl

theorem right_diff (a b : Bool) :
    (gate g a b ^^ gate g a (!b)) = (a == g.u) := by
  rcases g with ⟨u,v,c⟩
  cases a <;> cases b <;> cases u <;> cases v <;> cases c <;> rfl

theorem right_sensitive (b : Bool) : gate g g.u b ≠ gate g g.u (!b) := by
  intro e
  have h := right_diff g g.u b
  rw [e,Bool.xor_self] at h
  simp at h

def drive (s : Signal) (x : Tape) : Nat → Bool
  | 0 => gate g s.1 s.2
  | 1 => gate g (x 0) s.1
  | i+2 => gate g (x (i+1)) (x i)

def act (s : Signal) : Transform := fun x i => x i ^^ drive g s x i

theorem triangular (s : Signal) : Unitriangular (act g s) := by
  intro a b i h
  have e : drive g s a i=drive g s b i := by
    match i with
    | 0 => rfl
    | 1 => simp only [drive,h 0 (by omega)]
    | i+2 => simp only [drive,h (i+1) (by omega),h i (by omega)]
  simp only [act,e]
  exact (show ∀a b c : Bool, ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b) by decide) _ _ _

def undo (s : Signal) (x : Tape) : Tape
  | 0 => x 0 ^^ gate g s.1 s.2
  | 1 => x 1 ^^ gate g (undo s x 0) s.1
  | i+2 => x (i+2) ^^ gate g (undo s x (i+1)) (undo s x i)

theorem redo (s : Signal) (x : Tape) : act g s (undo g s x)=x := by
  funext i
  match i with
  | 0 => simp [act,drive,undo]
  | 1 => simp [act,drive,undo]
  | i+2 =>
    change (undo g s x (i+2) ^^ gate g (undo g s x (i+1)) (undo g s x i))=_
    rw [undo]
    simp [Bool.xor_assoc]

/-- Actual exterior in the frame moving one site east per tick. -/
def field (z : Tape) : Nat → Tape
  | 0 => z
  | t+1 => fun i => field z t i ^^ gate g (field z t (i+1)) (field z t (i+2))

def key (z : Tape) (t : Nat) : Signal := (field g z t 0,field g z t 1)

def motion (z : Tape) : Nat → Transform
  | 0 => id
  | t+1 => fun x => act g (key g z t) (motion z t x)

theorem rules (z : Tape) (t : Nat) : Unitriangular (motion g z t) := by
  induction t with
  | zero => intro a b i h; rfl
  | succ t ih => exact ih.comp (triangular g _)

theorem onto (z : Tape) (t : Nat) (x : Tape) : ∃ y, motion g z t y = x := by
  induction t generalizing x with
  | zero => exact ⟨x,rfl⟩
  | succ t ih =>
    obtain ⟨y,e⟩ := ih (undo g (key g z t) x)
    exact ⟨y,by simp only [motion,e,redo]⟩

end Rule30.Coarse
