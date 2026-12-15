import Rule30.ForwardLoomGridChain

/-! At each sweep the low bits of six run lengths determine the
rounding and next phase. Any higher binary digits simply shift. -/
namespace Rule30.ForwardLoom.Grid.Runs

def layer (x y : Runs) (t : Int) : Runs :=
  ⟨x.p,x.a+t*y.a,x.b+t*y.b,x.c+t*y.c,x.d+t*y.d,x.e+t*y.e,x.f+t*y.f⟩

variable (x y z : Runs) (t u : Int)

theorem overlay :
    x.layer (y.layer z t) u=(x.layer y u).layer z (u*t) := by
  simp only [layer,Int.mul_add,Int.mul_assoc,Int.add_assoc]

theorem exchange : (x.layer y t).layer z u=(x.layer z u).layer y t := by
  simp only [layer];congr 1 <;> omega

theorem downLayer : (x.layer y (2*t)).down=x.down.layer y t := by
  simp only [down,sum,layer,Int.mul_assoc]
  congr 1 <;> omega

theorem feeLayer : (x.layer y (2*t)).fee=x.fee := by
  rw [fee,downLayer,fee]
  simp only [sum,layer,Int.mul_assoc]
  omega

theorem descend (k : Nat) :
    Chain (x.layer y (2^k)) ((x.jump k).layer y 1) (x.bill k) := by
  induction k generalizing x with
  | zero => exact Chain.refl _
  | succ k ih =>
    have d := next (x.layer y (2^(k+1)))
    rw [Int.pow_succ,Int.mul_comm _ 2,downLayer,feeLayer] at d
    rw [Int.pow_succ,Int.mul_comm _ 2]
    exact d.thenStep (ih _)

def empty : Runs := ⟨0,0,0,0,0,0,0⟩

theorem plain (e : y.p=0) (k : Nat) : Chain (empty.layer y (2^k)) y 0 := by
  have h := descend empty y k
  rw [fixed (x:=empty) rfl,free (x:=empty) rfl rfl] at h
  have q : empty.layer y 1=y := by cases y;simp only [layer,empty,Int.one_mul,Int.zero_add];congr 1;exact e.symm
  rw [q] at h
  exact h

theorem clear {k : Nat} (l : 3≤k) (e : (x.jump 3).down=x.jump 3) :
    x.jump k=x.jump 3 := by
  rw [show k=(k-3)+3 by omega]
  have h : ∀d,x.jump (d+3)=(x.jump 3).jump d := by intro d;rfl
  rw [h,fixed e]

theorem skip {k : Nat} (l : 3≤k) (e : (x.jump 3).down=x.jump 3)
    (b : (x.jump 3).fee=0) : x.bill k=x.bill 3 := by
  have h : ∀d,x.bill (3+d)=x.bill 3+(x.jump 3).bill d := by
    intro d
    rw [Nat.add_comm 3 d]
    change x.fee+(x.down.fee+(x.down.down.fee+(x.jump 3).bill d))=
      (x.fee+(x.down.fee+(x.down.down.fee+0)))+(x.jump 3).bill d
    omega
  rw [show k=3+(k-3) by omega,h,free e b,Int.add_zero]

end Rule30.ForwardLoom.Grid.Runs
