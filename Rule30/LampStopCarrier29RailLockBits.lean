import Rule30.LampStopCarrier29RailLockCode

/-! Correctness of the parallel prefix calculation, including the wrap bit. -/
namespace Rule30.LampStop.Carrier29.RailLock
set_option Elab.async false

theorem shiftXor (a b k : Nat) : (a ^^^ b) <<< k=(a <<< k) ^^^ (b <<< k) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_shiftLeft,Nat.testBit_xor,Nat.testBit_xor,
    Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
  cases decide (t≥k) <;> rfl

theorem combine {n d z : Nat} (e : z ^^^ (z <<< 1)=n ^^^ (n <<< d)) :
    let u := z ^^^ (z <<< d)
    u ^^^ (u <<< 1)=n ^^^ (n <<< (d+d)) := by
  dsimp only
  have r : z <<< d <<< 1=z <<< 1 <<< d := by
    rw [←Nat.shiftLeft_add,←Nat.shiftLeft_add,Nat.add_comm d 1]
  calc
    _ = (z ^^^ (z <<< 1)) ^^^ ((z ^^^ (z <<< 1)) <<< d) := by
      rw [shiftXor,shiftXor,r]
      simp only [Nat.xor_assoc]
      rw [←Nat.xor_assoc (z <<< d),Nat.xor_comm (z <<< d),Nat.xor_assoc]
    _ = _ := by
      rw [e,shiftXor,←Nat.shiftLeft_add,Nat.xor_assoc,
        ←Nat.xor_assoc (n <<< d),Nat.xor_self,Nat.zero_xor]

theorem prefixLaw (n : Nat) :
    foldUp n ^^^ (foldUp n <<< 1)=n ^^^ (n <<< 64) := by
  have h : n ^^^ (n <<< 1)=n ^^^ (n <<< 1) := rfl
  exact combine (combine (combine (combine (combine (combine h)))))

def predict (s : Face) (b : Bool) (t : Nat) := b ^^ (foldUp s.any <<< 1).testBit t

theorem base (s : Face) (b : Bool) : predict s b 0=b := by
  simp [predict,Nat.testBit_shiftLeft]

theorem tick (s : Face) (b : Bool) {t : Nat} (l : t<58) :
    predict s b (t+1)=(predict s b t ^^ s.any.testBit t) := by
  have e := congrArg (fun n => Nat.testBit n t) (prefixLaw s.any)
  dsimp only at e
  rw [Nat.testBit_xor,Nat.testBit_xor,Nat.testBit_shiftLeft (i:=64),
    decide_eq_false (by omega),Bool.false_and,Bool.xor_false] at e
  unfold predict
  rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,Nat.add_sub_cancel,←e]
  cases (foldUp s.any).testBit t <;> cases (foldUp s.any <<< 1).testBit t <;> cases b <;> rfl

theorem forward (s : Face) (b : Bool) {t : Nat} (l : t<58) :
    (raw s b).testBit t=predict s b t := by
  rw [raw,Nat.testBit_and,Nat.testBit_xor,mask,Nat.testBit_two_pow_sub_one,decide_eq_true l,
    Bool.and_true]
  unfold predict
  cases b
  · simp
  · simp only [if_true,Nat.testBit_two_pow_sub_one,decide_eq_true l]
    rw [Bool.xor_comm]

theorem close (s : Face) (b : Bool) :
    wraps s=true ↔ predict s b 58=b := by
  rw [wraps,predict,Nat.testBit_shiftLeft]
  change (!((foldUp s.any).testBit 57))=true ↔ (b ^^ (true && (foldUp s.any).testBit 57))=b
  cases b <;> cases (foldUp s.any).testBit 57 <;> decide

theorem doubleOf (w : Nat) (u : ∀j≥58,w.testBit j=false)
    (h : ∀j<29,w.testBit (j+29)=w.testBit j) : double w=true := by
  rw [double,beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight,Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.add_comm 29 i]
  by_cases l : i<29
  · rw [decide_eq_true l,Bool.and_true,h i l]
  rw [decide_eq_false l,Bool.and_false,u _ (by omega)]

end Rule30.LampStop.Carrier29.RailLock
