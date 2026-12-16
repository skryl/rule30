import Rule30.BobbinCascadePage

namespace Rule30.ForwardLoom.Bobbin.Fifo.Cascade
open Action (act below)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

theorem offset (s : Phase) (n : Nat) :
    (visitAt s n).1=s.1+phase n ∧ (visitAt s (5*n)).2=s.2+phase n := by
  have e (x : Digit) : x=x+phase 0 := by decide +revert
  have a (x y : Digit) : x+y+1=x+(y+1) := by decide +revert
  induction n with
  | zero => exact ⟨e _,e _⟩
  | succ n ih =>
    rw [visitAt,Nat.mul_succ,later,fifth,phase.add]
    exact ⟨(congrArg (·+1) ih.1).trans (a _ _),(congrArg (·+1) ih.2).trans (a _ _)⟩

theorem firstReturn (s : Phase) (n : Nat) (g : visitAt s n=s) : n%25=0 := by
  have same (x y : Digit) : x=x+y → y=0 := by decide +revert
  have zero (x : Digit) (k : Nat) (h : x=x+phase k) : k%5=0 :=
    congrArg Fin.val (same _ _ h)
  have a := (offset s n).1
  rw [g] at a
  have b := zero _ _ a
  have c := (offset s (n/5)).2
  rw [show 5*(n/5)=n by omega,g] at c
  have d := zero _ _ c
  omega

theorem distinct (s : Phase) (i j : Nat) (a b : Bool)
    (l : i<j) (f : j<i+25) :
    label (visitAt s i) a ≠ label (visitAt s j) b := by
  intro h
  have e := (separate _ _ _ _ h).1
  rw [show j=i+(j-i) by omega,later] at e
  have := firstReturn _ _ e.symm
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Cascade
