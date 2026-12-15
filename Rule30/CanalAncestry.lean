import Rule30.WatchHeadCanalWall

/-!
An exact backward step for a finite strip of Rule 30. The two cells
straddling the right edge are free. They determine every cell to the left
that is needed to produce the specified output. No periodicity hypothesis
is needed for this step.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ancestry
open Packet

def prepend (d : Bool) (z : Nat) := (z <<< 1) ||| d.toNat

theorem low (d : Bool) (z : Nat) : (prepend d z).testBit 0=d := by
  cases d <;> simp [prepend,Nat.testBit_or,Nat.testBit_shiftLeft]

theorem high (d : Bool) (z i : Nat) : (prepend d z).testBit (i+1)=z.testBit i := by
  rw [prepend,Nat.testBit_or,Nat.testBit_shiftLeft]
  cases d <;> simp [Nat.testBit_succ]

def pull (w : Nat) : Nat → Nat → Nat
  | 0,z => z
  | n+1,z => pull w n (prepend (localRule (w.testBit n) (z.testBit 0) (z.testBit 1)) z)

theorem tail (w n z i : Nat) : (pull w n z).testBit (n+i)=z.testBit i := by
  induction n generalizing z i with
  | zero => simp [pull]
  | succ n ih =>
    rw [pull,show n+1+i=n+(i+1) by omega,ih,high]

private theorem cancel (a b c : Bool) : localRule (localRule a b c) b c=a := by
  cases a <;> cases b <;> cases c <;> rfl

theorem output (w n z i : Nat) (h : i<n) :
    localRule ((pull w n z).testBit i) ((pull w n z).testBit (i+1))
      ((pull w n z).testBit (i+2))=w.testBit i := by
  induction n generalizing z with
  | zero => omega
  | succ n ih =>
    rw [pull]
    by_cases e : i=n
    · subst i
      rw [tail w n _ 1,tail w n _ 2,show ∀ z,(pull w n z).testBit n=z.testBit 0 from fun z => tail w n z 0,low,
        high _ _ 0,high _ _ 1,cancel]
    exact ih _ (by omega)

variable {x : Row} {b : Int} {w n z : Nat}

theorem realize (a : Has x b (n+2) (pull w n z)) :
    Has (step x) (b+1) n w ∧ Has x (b+↑n) 2 z := by
  constructor
  · intro i h
    rw [←output w n z i h,a _ (by omega),a _ (by omega),a _ (by omega),step]
    congr 2 <;> omega
  intro i h
  rw [←tail w n z i,a _ (by omega)]
  congr 1
  omega

theorem reconstruct (a : Has (step x) (b+1) n w) (d : Has x (b+↑n) 2 z) :
    Has x b (n+2) (pull w n z) := by
  intro i hi
  suffices ∀ j : Nat, i+j=n+1 → (pull w n z).testBit i=x (b+↑i) from
    this (n+1-i) (by omega)
  intro j
  induction j using Nat.strongRecOn generalizing i with
  | ind j ih =>
    intro e
    by_cases r : i<n
    · have g := output w n z i r
      rw [ih (j-1) (by omega) (i+1) (by omega) (by omega),
          ih (j-2) (by omega) (i+2) (by omega) (by omega),a _ r,step,
          show b+1+↑i-1=b+↑i by omega,show b+1+↑i=b+↑(i+1:Nat) by omega,
          show b+↑(i+1:Nat)+1=b+↑(i+2:Nat) by omega] at g
      exact (cancel _ _ _).symm.trans ((congrArg (fun y =>
        localRule y (x (b+↑(i+1:Nat))) (x (b+↑(i+2:Nat)))) g).trans (cancel _ _ _))
    rw [show i=n+(i-n) by omega,tail,d _ (by omega)]
    congr 1
    omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ancestry
