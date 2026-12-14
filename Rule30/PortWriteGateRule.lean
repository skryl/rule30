import Rule30.PortWriteGatePrefix

/-!
The update is a single autonomous arithmetic map. Prepend a fixed
16-bit block and apply fourteen right-moving Rule 30 steps.
-/
namespace Rule30.PortWrite.Gate

def join (v : Bits) : Bits := fun i => if i<16 then mask.testBit i else v (i-16)

theorem prepended (v : Bits) : read (move (row v) 0 16)=join v := by
  funext i
  rw [read,move,run,row,start,load,join]
  by_cases h : i<16
  · rw [if_pos h,if_pos (by omega),show (i:Int)+1-↑(16:Nat)=↑i-15 by omega,raw i h]
  rw [if_neg h,if_neg (by omega)]
  congr 1
  omega

theorem action (v : Bits) : next v=coast (join v) 14 := by
  have e := context (move (row v) 0 16) 14 0
  rw [prepended,move_add,Nat.zero_add,Nat.add_zero] at e
  rw [←e,← show record v 1=next v from advance v 0,←(stage v 1).2,station]
  funext i
  simp only [suffix,read,move,Nat.mul_one]
  congr 1
  omega

def flowWord (x : Nat) : Nat := x ^^^ ((x >>> 1) ||| (x >>> 2))

def travel (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => flowWord (travel x k)

def update (x : Nat) := travel (mask ||| (x <<< 16)) 14


theorem travels (x n : Nat) : coast x.testBit n=(travel x n).testBit := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [coast,ih,travel]
    funext i
    simp only [flow,flowWord,localRule,Nat.testBit_xor,Nat.testBit_or,
      Nat.testBit_shiftRight,Nat.add_comm i]

theorem arithmetic (x : Nat) : next x.testBit=(update x).testBit := by
  have j : join x.testBit=(mask ||| (x <<< 16)).testBit := by
    funext i
    simp only [join,Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases l : i<16
    · rw [if_pos l,decide_eq_false (by omega : ¬ 16≤i),Bool.false_and,Bool.or_false]
    have u := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (show mask<2^16 by decide) (Nat.pow_le_pow_right (by decide) (show 16≤i by omega)))
    rw [if_neg l,decide_eq_true (by omega : 16≤i),Bool.true_and,u,Bool.false_or]
  rw [action,j,travels,update]

theorem repeated (x k : Nat) :
    record x.testBit k=(iterateSource update x k).testBit := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have shift (v : Bits) (j : Nat) : record v (j+1)=record (next v) j := by
      induction j with
      | zero => exact advance _ 0
      | succ j hj => rw [advance,hj,← advance]
    rw [shift,arithmetic,iterateSource,ih]

end Rule30.PortWrite.Gate
