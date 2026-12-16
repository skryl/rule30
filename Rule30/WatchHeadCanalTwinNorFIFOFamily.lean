import Rule30.WatchHeadCanalTwinNorFIFOTrace

/-! Each 100 block contributes one zero. The two data blocks
contribute a and b. The last 010 appends a one. At that point the
whole tape consists of generated bits and starts with 3n zeros. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.FIFO
open Rule30.CyclicScan.Twin (Bits)
open Compass.Pulse (Word)
open Write (consumed appended eval letter)
set_option Elab.async false

def pads : Nat → Word
  | 0 => []
  | n+1 => letter false ++ pads n

def blank (n : Nat) := List.replicate n false
def initial (a b : Bool) : Bits := (!b,!a)
def pending (n : Nat) (a b : Bool) := letter true ++ (blank (3*n) ++ [a,b])
def tape (n : Nat) (a b : Bool) :=
  pads (3*n) ++ (letter a ++ (letter b ++ letter true))
def zeros (i : Nat) := List.replicate i (Write.command Write.zero)
def sends (n : Nat) := zeros (3*n) ++ [Write.command Write.send,Write.command Write.send]
def flush (n : Nat) := List.replicate n (Write.command Write.drain)
def finish (n : Nat) := Write.command Write.one :: flush n
def code (n : Nat) := sends n ++ finish n

variable {n : Nat} {a b : Bool} {z : Bits} {u : Word}

theorem sizes (n : Nat) :
    (sends n).length=3*n+2 ∧ (finish n).length=n+1 ∧ (code n).length=4*n+3 := by
  simp [sends,finish,code,zeros,flush]
  omega

theorem inputLength (n : Nat) (a b : Bool) : (tape n a b).length=9*n+9 := by
  have e (k : Nat) : (pads k).length=3*k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pads,List.length_append,ih,letter];simp;omega
  simp only [tape,List.length_append,e,letter,List.length_cons,List.length_nil]
  omega

theorem zeroEval (k : Nat) (z : Bits) : eval (zeros k) z=z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [zeros,List.replicate_succ];exact ih

theorem flushEval (k : Nat) (z : Bits) : eval (flush k) z=z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [flush,List.replicate_succ];exact ih

theorem evalSends (n : Nat) (a b : Bool) : eval (sends n) (initial a b)=(b,a) := by
  rw [sends,eval,List.foldl_append]
  change eval _ (eval (zeros (3*n)) (initial a b))=_
  rw [zeroEval]
  cases a <;> cases b <;> rfl

theorem evalFinish (n : Nat) (a b : Bool) : eval (finish n) (b,a)=(!a,!b) :=
  flushEval n (!a,!b)

theorem evalCode (n : Nat) (a b : Bool) : eval (code n) (initial a b)=(!a,!b) := by
  rw [code,eval,List.foldl_append]
  change eval (finish n) (eval (sends n) (initial a b))=_
  rw [evalSends,evalFinish]

theorem fill (k : Nat) (u : Word) (z : Bits) :
    Fits (zeros k) z (pads k++u) (u++blank k) := by
  induction k generalizing u with
  | zero => simp [zeros,pads,Fits,blank]
  | succ k ih =>
    rw [zeros,List.replicate_succ,pads,List.append_assoc,Fits]
    refine ⟨pads k++u,rfl,?_⟩
    have g := ih (u++[false])
    rw [←List.append_assoc,List.append_assoc u,blank] at g
    rw [blank,List.replicate_succ]
    exact g

theorem drainZeros (n : Nat) (u : Word) (z : Bits) :
    Fits (flush n) z (blank (3*n)++u) u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [flush,List.replicate_succ,Fits,show 3*(n+1)=3*n+3 by omega]
    refine ⟨blank (3*n)++u,?_,?_⟩
    · rw [blank,List.replicate_succ,List.replicate_succ,List.replicate_succ]
      rfl
    rw [show appended (Write.command Write.drain).1 z=[] by rfl,List.append_nil]
    exact ih

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.FIFO
