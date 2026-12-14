import Rule30.CompassTritRoom

/-!
The low trit of X can select the next operation on Y. Give Y the
value two and put a zero code digit at the edge. A division moves
the complemented low trit of X into Y. The very next command uses
the changed Y, with no possibility of another immediate division.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Trit
open Gray (Words)
open Sweep (target)

theorem edgeZero {c : Nat} (h : c%3=0) : target (pack c)=0 := by
  rw [edge,pack]
  by_cases p : c=0
  · simp [p]
  rw [if_neg p,h,push]
  have z := aligned (pack (c/3)) (pair 0) (by decide)
  rw [Nat.testBit_add_one _ 1,Nat.testBit_add_one _ 0,Nat.testBit_zero,Nat.testBit_zero]
  simp [pair] at z ⊢
  omega

def source (d x t : Nat) := pack (combine (d+1) ⟨3*x+t,2⟩)

theorem transfer (d x : Nat) {t : Nat} (h : t<3) :
    let n := source d x t
    valid n ∧ registers (d+1) n=⟨3*x+t,2⟩ ∧ target n=0 ∧
      registers (d+1) (step n)=⟨x,base d*(2-t)⟩ ∧ 0<target (step n) := by
  let u : Words := ⟨3*x+t,2⟩
  have p := positive d
  have b : u.y<base (d+1) := by rw [radix];change 2<_;omega
  have z : target (source d x t)=0 := by
    refine edgeZero ?_
    rw [combine,radix,Nat.mul_assoc]
    dsimp only
    omega
  have e : registers (d+1) (source d x t)=u := by
    rw [registers,source,(unpack _).2]
    exact decodes b
  have v : valid (source d x t) := (unpack _).1
  have a := Sweep.distinct (source d x t)
  change _≠target (step _) at a
  refine ⟨v,e,z,?_,by omega⟩
  rw [(counterStep v (d+1)).2,e,z,run,divide]
  simp [u,show (3*x+t)/3=x by omega,show (3*x+t)%3=t by omega]

theorem branch (d x : Nat) :
    let a := source d x 2
    let b := source d x 1
    registers (d+1) (step a)=⟨x,0⟩ ∧ registers (d+1) (step b)=⟨x,base d⟩ ∧
      registers (d+1) (step (step a))=⟨x+1,base (d+1)-1⟩ ∧
      registers (d+1) (step (step b))=⟨x,base d-1⟩ := by
  obtain ⟨f,_,_,a,p⟩ := transfer d x (by decide : 2<3)
  obtain ⟨g,_,_,b,q⟩ := transfer d x (by decide : 1<3)
  simp only [Nat.sub_self,Nat.mul_zero,show 2-1=1 by decide,Nat.mul_one] at a b
  refine ⟨a,b,?_,?_⟩
  · rw [(counterStep (transition f).1 _).2,a,run,decide_eq_false (by omega),if_neg (by decide)]
    simp [advance]
  rw [(counterStep (transition g).1 _).2,b,run,decide_eq_false (by omega),if_neg (by decide)]
  simp [advance,Nat.ne_of_gt (positive d)]

end Rule30.Rotor.Front.Pair.Compass.Trit
