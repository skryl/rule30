import Rule30.DoubleRelayRadixProgram

/-!
Ordinary instruction paths inside the 130-tick and 390-tick jobs.
The first transfer tests for sizes below four, the second counts
completed pairs modulo four, and the final test adjusts the actual
quotient by the signed difference of two digits.
-/
namespace Rule30.Two.RelayRadix
open RelayDigit (Job Label low)

variable {out : Digit}

theorem firstFour (h : Table) (y : Nat) :
    Path h out ⟨start,0,y+4⟩ 8 ⟨.pull,4,y⟩ := by
  apply checked
  simp [checks,perform,Two.step,program,start,enough,stepDigit]

theorem four (h : Table) (x y : Nat) :
    Path h out ⟨.pull,x,y+4⟩ 8 ⟨.pull,x+4,y⟩ := by
  apply checked
  simp [checks,perform,Two.step,program]

theorem enter (h : Table) (x : Nat) (a : Digit) :
    Path h out ⟨.pull,x,value a⟩ (2*value a+1) ⟨.first (false,false),x+value a,0⟩ := by
  rcases a with ⟨g,c⟩
  cases g <;> cases c <;> apply checked <;>
    simp [checks,perform,Two.step,program,value,Bool.toNat]

set_option maxHeartbeats 1200000 in
theorem startPairs (h : Table) (x : Nat) (v : Digit) (r : Bool) :
    Path h out ⟨.first (false,false),x+(2*value v+r.toNat),0⟩ (3*value v+r.toNat)
      ⟨test v r,x,value v⟩ := by
  rcases v with ⟨g,c⟩
  cases g <;> cases c <;> cases r <;> apply checked <;>
    simp [test,checks,perform,Two.step,program,stepDigit,value,Bool.toNat]

set_option maxHeartbeats 1200000 in
theorem eight (h : Table) (x y : Nat) (v : Digit) (r : Bool) :
    Path h out ⟨test v r,x+8,y⟩ 12 ⟨test v r,x,y+4⟩ := by
  rcases v with ⟨g,c⟩
  cases g <;> cases c <;> cases r <;> apply checked <;>
    simp [test,checks,perform,Two.step,program,stepDigit]

set_option maxHeartbeats 1200000 in
theorem adjusted (h : Table) (x : Nat) (v a : Digit) :
    Path h out ⟨adjust v a,0,x+value v⟩ (distance v a) ⟨start,0,x+value a⟩ := by
  rcases v with ⟨g,c⟩
  rcases a with ⟨f,b⟩
  cases g <;> cases c <;> cases f <;> cases b <;> apply checked <;>
    simp [test,checks,perform,Two.step,program,adjust,value,distance,Bool.toNat]

theorem residual (h : Table) (a : Digit) :
    Path h out (entry 0 a) (value a) (emptied a) := by
  rcases a with ⟨g,c⟩
  cases g <;> cases c <;> apply checked <;>
    simp [entry,emptied,start,checks,perform,Two.step,program,enough,stepDigit,value,Bool.toNat]

theorem adjustEnd (h : Table) (u : Nat) (v a : Digit) :
    Path h out ⟨adjust v a,0,4*u+value v⟩ (distance v a+(if u=0 then value a else 0))
      (source (.load 0 u) a) := by
  cases u with
  | zero => exact (adjusted h 0 v a).after (residual h a)
  | succ u => rw [if_neg (by omega),Nat.add_zero];exact adjusted h _ _ _

theorem close (h : Table) (u : Nat) (a : Digit) (b : Bool) :
    let v := half b a
    Path h (apply h b a) ⟨test v a.2,0,4*u+value v⟩ (amount v (apply h b a) u)
      (source (.load 0 u) (apply h b a)) := by
  dsimp only
  rw [amount,show ∀ i j : Nat, 1+i+j=i+j+1 by intros;omega]
  apply Path.more
  · unfold test;split <;> simp
  · rcases a with ⟨g,c⟩;cases c <;> rfl
  rcases a with ⟨g,c⟩
  cases c <;> exact adjustEnd h _ _ _

end Rule30.Two.RelayRadix
