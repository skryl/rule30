import Rule30.ForwardLoomFoldTape

/-! For b at most c, any power-of-two divisor c of n produces
the same exact time correction. In particular neither operand
needs to be recovered by the clock installer. -/
namespace Rule30.ForwardLoom.Fold
open Grid (Runs)
open Grid.Runs
open Spark.Source (group tape cfg bank pop program Stops)

def model (n b c : Nat) : Runs :=
  ⟨0,16*(n:Int)+2*c,8*(n:Int)+b-2*c,0,0,0,0⟩

theorem digits (k m : Nat) : pop (2^k*m)=pop m := by
  induction k with
  | zero => rw [Nat.pow_zero,Nat.one_mul]
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc,Spark.Source.popStep,show 2*(2^k*m)/2=2^k*m by omega,ih]
    omega

variable (n : Nat) {b c : Nat}

theorem joined (c b : Nat) : (model n b c).row=cfg 0 (payload n b c) := by
  simp only [model,row,payload,tape,group.eq_1,List.append_nil,
    show (0:Int).toNat=0 from rfl,boundary,residual]
  apply congrArg (cfg 0)
  congr 2 <;> omega

theorem ready (l : c≤n) (b : Nat) : (model n b c).ok := by
  simp only [model,ok];omega

theorem total (c b : Nat) :
    (model n b c).sum=24*(n:Int)+b := by
  simp only [model,sum];omega

theorem exactShape (k m b : Nat) :
    model (2^k*m) b (2^k)=(carry 0 b).layer (swap.layer (corePair m) (2^3)) (2^k) := by
  simp only [model,carry,swap,layer,corePair,Int.natCast_mul,Int.natCast_pow,
    show (2:Int)^3=8 from rfl,Int.mul_add]
  rw [show (↑(2:Nat):Int)=2 from rfl]
  simp only [Int.mul_left_comm ((2:Int)^k) 8,Int.mul_left_comm ((2:Int)^k) 2]
  congr 1 <;> omega

theorem drained (h : 0<b) (l : c≤n) (a : good n b c) :
    (model n b c).drains (-4+ -4*(pop n:Int)) := by
  obtain ⟨u,⟨k,rfl⟩,m,rfl⟩ := a
  have z := ready _ l b
  rw [exactShape,digits]
  rw [exactShape] at z
  have e : (b:Int)≤2^k := by
    have w : (b:Int)≤↑(2^k:Nat) := by omega
    rw [Int.natCast_pow] at w
    exact w
  exact (advance k (by omega) e (corePair m) rfl).clock z _ (baseDrain m)

theorem duration (h : 0<b) (u : b≤n) (a : good n b c) :
    Stops (CTS.initial program (payload n b c)) (index n-span n b) := by
  have v : 0<n := by omega
  have l := Nat.le_of_dvd v a.2.2
  obtain ⟨_,f⟩ := drained n h l a
  rw [joined n c,total n c] at f
  have t : index n-span n b=(4*(24*(n:Int)+b)+(-4+ -4*(pop n:Int))).toNat := by
    have := Spark.Source.popSmall n
    unfold index span count;omega
  rw [t];exact f

end Rule30.ForwardLoom.Fold
