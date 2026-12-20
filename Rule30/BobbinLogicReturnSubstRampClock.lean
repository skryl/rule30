import Rule30.BobbinLogicReturnSubstRamp

/-! Equivalent elapsed times give exactly the same final symbols.
A certificate at one small representative age applies to all ages
in its residue class. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst.Ramp
open Action (rep)
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends)
set_option Elab.async false

variable {k n : Nat} {a b t w : Tape} {p : Digit}

theorem accumulated_eq (e : k%5=n%5) (p : Digit) (w : Word) :
    accumulated k p w=accumulated n p w := by
  unfold accumulated
  apply congrArg (fun j => p+j)
  apply Fin.ext
  simp only [phase]
  rw [Nat.add_mod,Nat.add_mod (w.count true) ((n+1)*_),
    Nat.mul_mod,Nat.mul_mod (n+1),Nat.add_mod k 1,Nat.add_mod n 1,e]

theorem readout_eq (e : k%5=n%5) (p : Digit) (w : Word) :
    readout k p w=readout n p w := by
  have j : phase (k+1)=phase (n+1) := by
    rw [phase.add,phase.add,show phase k=phase n from Fin.ext e]
  induction w generalizing p with
  | nil => rfl
  | cons i w ih =>
    cases i
    · rw [readout,readout,j,ih]
    rw [readout,readout,ih]

theorem duration (k : Nat) (p : Digit) : (path k p).length=3*k+5 := by
  have u : (wait k).length=3*k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change ([4,4,4] ++ wait k).length=3*(k+1)
      rw [List.length_append,ih];simp;omega
  rw [path,stem,List.length_append,List.length_append,List.length_append,u]
  simp;omega

theorem certify (e : k%5=n%5) (w : Word)
    (h : accumulated n p w=p) (f : Reel.check a (readout n p w) b t=true) :
    Sends (path k p ++ a) (binary w) (path k p ++ b) t := by
  have r := reading k p w
  rw [accumulated_eq e,readout_eq e,h] at r
  exact r.thenRun (Reel.sound f)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst.Ramp
