import Rule30.CompassTritPair

/-!
After division both second commands reach 1, then 2 and then
the end of the initial run of binary ones. In the first input this
third scan finds address d+5 and stops the whole search. In the
second it passes that address and finds d+6.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Trit
open Sweep (target)
open Gray (index)
open Tally (point indexed)

theorem endRun (d m : Nat) : tape d m+7=point (d+5) m := by
  have p := indexed (d+2) m
  have a := indexed (d+5) m
  rw [show d+5=3+(d+2) by omega,Nat.pow_add,Nat.mul_assoc,←p,show 2^3=8 by decide] at a
  rw [show 3+(d+2)=d+5 by omega] at a
  unfold tape block
  omega

theorem third {m : Nat} (h : m%2=0) (d : Nat) : d+5=index (tape d m+7) := by
  apply (Gray.selected (m:=m/2) _).symm
  rw [endRun,indexed,show 2*(m/2)=m by omega]

theorem earlier (d m : Nat) :
    index (tape d m)=0 ∧ index (tape d m+1)=1 ∧ index (tape d m+3)=2 := by
  let b := block d m
  have a : tape d m=8*b := rfl
  rw [a]
  exact ⟨Gray.selected (m:=4*b) (by rw [Nat.pow_zero];omega),
    Gray.selected (m:=2*b) (by rw [Nat.pow_one];omega),
    Gray.selected (m:=b) (by rw [show 2^2=4 by decide];omega)⟩

theorem firstTwo (d m : Nat) :
    let n := tape d m
    step n=n+1 ∧ 1<target (n+1) ∧ 2<target (n+3) ∧
      target (n+1)=target (n+7) := by
  let n := tape d m
  obtain ⟨a,b,c⟩ := earlier d m
  have u : 1<target (n+1) := by
    have h : (n+1).testBit (1+2)=true := by
      rw [show 1+2=0+3 by decide,Nat.testBit_add,Nat.testBit_zero,show 2^3=8 by decide]
      have := ones d m
      unfold n tape
      exact decide_eq_true (by omega)
    have g := Sweep.choose b.symm
    exact of_decide_eq_true (g.2.symm.trans (g.1.trans h))
  have v : 2<target (n+3) := by
    have h : (n+3).testBit (2+2)=true := by
      rw [show 2+2=0+4 by decide,Nat.testBit_add,Nat.testBit_zero,show 2^4=16 by decide]
      have := ones d m
      unfold n tape
      exact decide_eq_true (by omega)
    have g := Sweep.choose c.symm
    exact of_decide_eq_true (g.2.symm.trans (g.1.trans h))
  exact ⟨Sweep.ends a.symm (fires d m).symm,u,v,
    ((Sweep.promote c.symm v).trans (Sweep.promote b.symm u)).symm⟩

theorem fork (d x : Nat) :
    let k := d+5
    let a := left d x+7
    let b := right d x+7
    k=index a ∧ k+1=index b ∧ b=a+2^k ∧ target a=k ∧ k<target b := by
  have u := third (show 2*rest x%2=0 by omega) d
  have h := (suffix x).2.1
  have v := third (show rest x%2=0 by omega) (d+1)
  have f : right d x+7=left d x+7+2^(d+5) := by
    rw [right,left,endRun,endRun,show d+1+5=d+5+1 by omega,←Tally.increment]
    exact (Gray.odd _ _).symm
  have p : (left d x+7).testBit (d+5+2)=false := by
    rw [left,endRun,show d+5+2=2+(d+5) by omega,Nat.testBit_add,Tally.quotient,
      Nat.testBit_add_one,Nat.testBit_add_one,Nat.testBit_zero]
    exact decide_eq_false (by omega)
  have a := Sweep.choose u
  have b := Sweep.begins (left d x+7)
  have c := Sweep.begins (right d x+7)
  have y : ¬d+5<target (left d x+7) := of_decide_eq_false (a.2.symm.trans (a.1.trans p))
  change d+5=index (left d x+7) at u
  change d+5+1=index (right d x+7) at v
  exact ⟨u,v,f,by omega,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Trit
