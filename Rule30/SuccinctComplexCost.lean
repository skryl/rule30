import Rule30.SuccinctComplexPulse

/-!
Coded size before and after the arithmetic progression construction.
The bounds count the binary lengths of every repetition, including
the potentially large zero padding inside the moduli.
-/
namespace Rule30.Succinct.Complex.Nor
set_option maxHeartbeats 2500000
set_option Elab.async false

def exp (m g : Nat) := 3*m+4*g+2
def price (e : Nat) := 50+4*e

theorem limit (m : Nat) (p : Program) : span m p m≤2^exp m p.length := by
  have e : exp m p.length=(m+1)+(2*m+(4*p.length+1)) := by unfold exp;omega
  have h := Nat.mul_le_mul_right (stride m p) (show 1≤2^m from Nat.pow_pos (by decide))
  rw [Nat.one_mul] at h
  rw [e,Nat.pow_add,Nat.pow_add 2 (2*m),Nat.pow_add 2 (4*p.length),
    Nat.pow_mul,Nat.pow_mul,Nat.pow_succ',Nat.mul_assoc]
  change span m p m≤2*(2^m*(4^m*(16^p.length*2)))
  rw [←space,span]
  unfold stride at *
  omega

theorem logBound {n e : Nat} (l : n≤2^e) : n.log2≤e := by
  by_cases z : n=0
  · rw [z,Nat.log2_zero];omega
  have a : n.log2<e+1 := (Nat.log2_lt z).mpr (by
    rw [Nat.pow_succ']
    have := Nat.two_pow_pos e
    omega)
  omega

theorem copiesCost (w : Word) (n : Nat) :
    (Word.copies n w).code.length=w.code.length+5+2*n.log2 := by
  rw [Word.code,List.length_cons,List.length_cons,List.length_append,number_length]
  omega

theorem zerosCost (n : Nat) : (Word.zeros n).code.length=11+2*n.log2 := by
  rw [Word.zeros,copiesCost,Word.code,List.length_cons,List.length_cons,List.length_append,
    number_length,List.length_cons,List.length_nil]
  have h : (0+1:Nat).log2=0 := Nat.log2_two_pow (n:=0)
  omega

theorem joinCost (v w : Word) : (Word.join v w).code.length=v.code.length+w.code.length+2 := by
  rw [Word.code,List.length_cons,List.length_cons,List.length_append]

theorem fillCost (w : Word) (n : Nat) {e : Nat} (l : n≤2^e) :
    (fill n w).code.length≤w.code.length+13+2*e := by
  have h := logBound (Nat.le_trans (Nat.sub_le n w.width) l)
  rw [fill,joinCost,zerosCost]
  omega

theorem logicCost (o : Nat) (p : Program) (i : Nat) {e : Nat} (l : cap p≤2^e) :
    (logic o p i).code.length≤(p.length+1)*price e := by
  induction p generalizing i with
  | nil =>
    rw [logic,Word.code,List.length_cons,List.length_cons,List.length_append,number_length,
      List.length_cons,List.length_cons,List.length_nil,List.length_nil,Nat.one_mul,price]
    have h : (0+1+1:Nat).log2=1 := Nat.log2_two_pow (n:=1)
    omega
  | cons g p ih =>
    rw [cap] at l
    have t := ih (i+1) (by omega)
    have a := logBound (show weight p o i≤2^e from Nat.le_trans (Nat.le_of_lt (light _ _ _)) (by omega))
    rw [logic,stage,List.length_cons,Nat.succ_mul (p.length+1)]
    apply Nat.le_trans (fillCost _ _ l)
    rw [copiesCost,joinCost,copiesCost,zerosCost,show Nat.log2 2=1 from Nat.log2_two_pow (n:=1),
      show Nat.log2 4=2 from Nat.log2_two_pow (n:=2)]
    unfold price at *
    omega

theorem feedCost (m : Nat) (p : Program) (o r i : Nat) {e : Nat} (l : span m p r≤2^e) :
    (feed m p o r i).code.length≤(p.length+1+(r+1))*price e := by
  induction r generalizing i with
  | zero =>
    have a : stride m p≤2^e := by
      unfold span at l
      rw [Nat.pow_zero,Nat.one_mul] at l
      omega
    have b := logBound (Nat.le_trans (Nat.le_mul_of_pos_right (4^m) (pos p)) a)
    have t := logicCost o p i (Nat.le_trans (Nat.le_mul_of_pos_left (cap p)
      (show 0<4^m from Nat.pow_pos (by decide))) a)
    rw [feed,Nat.add_succ,Nat.add_zero,Nat.succ_mul]
    apply Nat.le_trans (fillCost _ _ l)
    rw [copiesCost]
    unfold price at *
    omega
  | succ r ih =>
    have a : pivot m p o r i≤2^e := by have := enough p m o r i;omega
    have b := fillCost (feed m p o r (i+1)) _ a
    have t := ih (i+1) (by unfold pivot at a;omega)
    rw [feed,Nat.add_succ (p.length+1) (r+1),Nat.succ_mul (p.length+1+(r+1))]
    apply Nat.le_trans (fillCost _ _ l)
    rw [copiesCost,show Nat.log2 2=1 from Nat.log2_two_pow (n:=1)]
    unfold price at *
    omega

theorem trainCost (n s k : Nat) {e : Nat} (a : n≤2^e) (b : s≤2^e) (c : k<s) :
    (train n s k).code.length≤50+8*e := by
  have l := logBound a
  have f := logBound b
  have g := logBound (show k≤2^e by omega)
  have h := logBound (show s-k-1≤2^e by omega)
  have d : (Word.lit [true]).code.length=6 := by
    rw [Word.code,List.length_cons,List.length_cons,List.length_append,number_length,
      List.length_cons,List.length_nil,show (0+1:Nat).log2=0 from Nat.log2_two_pow (n:=0)]
  rw [train,joinCost,copiesCost,pulse,joinCost,joinCost,d,zerosCost,zerosCost,zerosCost]
  omega

def cost (m g : Nat) := (g+1+(m+1))*price (exp m g)+50+8*exp m g

theorem quadratic (m : Nat) (p : Program) (o : Nat) :
    (table m p o).code.length+(samples m p o).code.length≤cost m p.length := by
  have t := limit m p
  have a := feedCost m p o m 0 t
  have l : 2^m≤2^exp m p.length := Nat.pow_le_pow_right (by decide) (by unfold exp;omega)
  have b : stride m p≤2^exp m p.length := by
    have := Nat.le_mul_of_pos_left (stride m p) (show 0<2^m from Nat.pow_pos (by decide))
    unfold span at t
    omega
  have c := trainCost _ _ _ l b (fits m p o)
  rw [table,samples,cost]
  omega

end Rule30.Succinct.Complex.Nor
