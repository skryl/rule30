import Rule30.DoubleRelayMassProgram

/-! The unit-instruction paths for loading, changing rates, and paying. -/
namespace Rule30.Two.RelayMass
open RelayDigit (Job low)
open RelayRadix (Digit spin half value stepDigit)

theorem firstFour (y : Nat) :
    Path ⟨start,0,y+4⟩ 6 ⟨.first (true,false),2,y⟩ := by
  apply checked
  simp [checks,perform,Two.step,program,start,enough,stepDigit]

theorem four (b : Bool) (x y : Nat) :
    Path ⟨.first (b,false),x,y+4⟩ 6 ⟨.first (!b,false),x+2,y⟩ := by
  cases b <;> apply checked <;> simp [checks,perform,Two.step,program,stepDigit]

theorem extra (b : Bool) (x y : Nat) :
    Path ⟨.first (b,false),x,y+8⟩ 12 ⟨.first (b,false),x+4,y⟩ := by
  have s := (four b x (y+4)).after (four (!b) (x+2) y)
  rw [Bool.not_not] at s
  exact s

theorem block (x y : Nat) (a : Digit) :
    Path (loading x (y+1) a) (3*credit a.1)
      ⟨.first (low (x+1),false),credit a.1*(x+1),weight y a⟩ := by
  have step : low (x+1)=(!low x) := by apply Bool.eq_iff_iff.mpr;simp [low];omega
  have eq : weight (y+1) a=weight y a+stride a.1 := by
    rw [weight,weight,Nat.mul_succ];omega
  rw [loading,eq,step,Nat.mul_succ]
  split
  · rename_i h;subst x
    cases k : a.1
    · exact firstFour _
    exact (firstFour (weight y a+8)).after (extra true 2 _)
  cases k : a.1
  · exact four _ _ _
  exact (four _ _ (weight y a+8)).after (extra _ _ _)

theorem remainder (b : Bool) (x : Nat) (a : Digit) :
    Path ⟨.first (b,false),x,value a⟩ (residual a) ⟨test (half b a) a.2,x+a.1.toNat,0⟩ := by
  rcases a with ⟨h,r⟩
  cases h <;> cases r <;> apply checked <;>
    simp [residual,checks,perform,Two.step,program,value,test,half,Bool.toNat,stepDigit]

theorem payment (h : Bool) (a : Digit) (x y n : Nat) (l : n≤12) :
    Path ⟨giving h a n,x,y⟩ n ⟨.pull h a,x,y+n⟩ := by
  induction n generalizing y with
  | zero => exact .nil
  | succ n ih =>
    apply Path.more (by simp [giving])
    simp only [giving,perform,Two.step,program,index,Nat.mod_eq_of_lt (show n<12 by omega),
      show y+(n+1)=y+1+n by omega]
    exact ih (y+1) (by omega)

theorem remove (f h : Bool) (a : Digit) (x y n : Nat) (l : n≤12) :
    Path ⟨taking f h a n,x+n,y⟩ n ⟨giving h a (award f a),x,y⟩ := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    apply Path.more (by simp [taking])
    simp only [taking,perform,Two.step,program,index,Nat.mod_eq_of_lt (show n<12 by omega),
      ← Nat.add_assoc]
    exact ih (by omega)

theorem paid (f h : Bool) (a : Digit) (x y n : Nat) (l : n≤12) :
    Path ⟨taking f h a n,x+n,y⟩ (n+award f a) ⟨.pull h a,x,y+award f a⟩ :=
  (remove f h a x y n l).after (payment h a x y (award f a)
    (by have := RelayRadix.digit a;have := width a.1;unfold award;split <;> omega))

theorem transfer (h : Bool) (a : Digit) (x y : Nat) :
    Path ⟨.pull h a,x+stride h,y⟩ (stride h+stride a.1) ⟨.pull h a,x,y+stride a.1⟩ := by
  have e := width h
  have g := paid false h a x y (stride h-1) (by omega)
  rw [show stride h+stride a.1=(stride h-1+stride a.1)+1 by omega,
    show x+stride h=x+(stride h-1)+1 by omega]
  exact .more (by simp) g

theorem residualPaid (a : Digit) :
    Path (entry 0 a) (value a) (emptied a) := by
  rcases a with ⟨g,c⟩
  cases g <;> cases c <;> apply checked <;>
    simp [entry,weight,emptied,start,checks,perform,Two.step,program,enough,stepDigit,value,Bool.toNat]

end Rule30.Two.RelayMass
