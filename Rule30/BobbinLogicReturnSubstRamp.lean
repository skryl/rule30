import Rule30.BobbinLogicReturnSubst

/-! Age a binary register for an arbitrary number of triples of phase
four. Each zero becomes a marked run of threes, each two a single
three. One final sweep emits the running weighted count at every zero.
This operation preserves all earlier phases. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst.Ramp
open Action (rep)
open Drift (Sends)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def wait (k : Nat) : Tape := rep [4,4,4] k
def stem (k : Nat) : Tape := [0] ++ wait k ++ [4,3,3]
def path (k : Nat) (p : Digit) := stem k ++ [p]
def binary (w : Word) := expand [0] [2] w

theorem hold (k : Nat) : Sends (wait k) [1] (wait k) [1] := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have e : Sends [4,4,4] [1] [4,4,4] [1] := ⟨rfl,rfl⟩
    exact e.thenRun ih

theorem age (k : Nat) :
    Sends (wait k) [0] (wait k) (rep [1] k ++ [0]) := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have e : Sends [4,4,4] [0] [4,4,4] ([1] ++ [0]) := ⟨rfl,rfl⟩
    exact e.thenRun ((hold k).join ih)

theorem tick (k : Nat) : Sends (stem k) [2] (stem k) [3] := by
  have x : Sends [0] [2] [0] [1] := ⟨rfl,rfl⟩
  have y : Sends [4,3,3] [1] [4,3,3] [3] := ⟨rfl,rfl⟩
  exact (x.thenRun (hold k)).thenRun y

theorem mark (k : Nat) :
    Sends (stem k) [0] (stem k) (rep [3] (k+1) ++ [0]) := by
  have x : Sends [0] [0] [0] [0] := ⟨rfl,rfl⟩
  have y : Sends [4,3,3] [1] [4,3,3] [3] := ⟨rfl,rfl⟩
  have z : Sends [4,3,3] [0] [4,3,3] [3,0] := ⟨rfl,rfl⟩
  rw [rep.back,List.append_assoc]
  exact (x.thenRun (age k)).thenRun ((Reel.copies y k).join z)

theorem count (n : Nat) (p : Digit) :
    send p (rep [3] n)=⟨p+phase n,[]⟩ := by
  induction n with
  | zero =>
    rw [rep,send.nil,show p+phase 0=p by decide +revert]
  | succ n ih =>
    rw [rep.back,send.append,ih,phase.add,
      show ∀p q : Digit,p+(q+1)=p+q+1 by decide];rfl

theorem two (k : Nat) (p : Digit) : Sends (path k p) [2] (path k (p+1)) [] :=
  (tick k).thenRun (Sends.row (by rfl))

theorem zero (k : Nat) (p : Digit) :
    Sends (path k p) [0] (path k (p+phase (k+1))) [p+phase (k+1)] := by
  apply (mark k).thenRun
  have e (q : Digit) : send q [0]=⟨q,[q]⟩ := by decide +revert
  exact Sends.row (by rw [send.append,count,e];rfl)

def accumulated (k : Nat) (p : Digit) (w : Word) :=
  p+phase (w.count true + (k+1)*w.count false)

def readout (k : Nat) (p : Digit) : Word → Tape
  | [] => []
  | true::w => readout k (p+1) w
  | false::w => (p+phase (k+1)) :: readout k (p+phase (k+1)) w

theorem plus (x y : Nat) : phase (x+y)=phase x+phase y := Fin.ext (Nat.add_mod _ _ _)

theorem reading (k : Nat) (p : Digit) (w : Word) :
    Sends (path k p) (binary w) (path k (accumulated k p w)) (readout k p w) := by
  induction w generalizing p with
  | nil =>
    rw [show accumulated k p []=p by
      simp only [accumulated,List.count_nil,Nat.mul_zero,Nat.add_zero]
      exact (show ∀p : Digit,p+phase 0=p by decide) p]
    exact Sends.empty _
  | cons i w ih =>
    have e (p x y : Digit) : p+(x+y)=p+x+y := by decide +revert
    cases i
    · have a : accumulated k p (false::w)=accumulated k (p+phase (k+1)) w := by
        simp [accumulated,List.count_cons,Nat.mul_succ]
        rw [show w.count true+((k+1)*w.count false+(k+1))=
            k+1+(w.count true+(k+1)*w.count false) by omega,plus,e]
      rw [a]
      exact (zero k p).join (ih _)
    have a : accumulated k p (true::w)=accumulated k (p+1) w := by
      simp [accumulated,List.count_cons]
      rw [show w.count true+1+(k+1)*w.count false=
          1+(w.count true+(k+1)*w.count false) by omega,plus,e]
      rfl
    rw [a]
    exact (two k p).join (ih _)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst.Ramp
