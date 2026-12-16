import Rule30.DoubleRelayBobbinTrackPostGlintSwitch
import Rule30.DoubleGuardCore

/-! Two opposite physical operands. The right-moving one is hidden
inside the two three-bit words 2 and 6. The left-moving bit crosses
a zero gap. Their first joint read is the AND at their meeting. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Glint.Meet
open Rule30.Double
set_option Elab.async false

def car (b : Bool) (t : Nat) :=
  if t%2=0 then (if b then 6 else 2 : Nat) else (if b then 5 else 3 : Nat)
def pulse (a : Bool) : Nat → Nat
  | 0 => a.toNat
  | t+1 =>
    let w := pulse a t
    (w <<< 2) ^^^ ((w <<< 1) ||| w)

def east (T : Nat) (a b : Bool) := car b 0 ^^^ (a.toNat <<< (2*T))

private theorem carH (b : Bool) (t : Nat) : H (car b t)=car b (t+1) := by
  unfold car
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;> split <;> split <;> first | omega | decide

private theorem split {x : Nat} (e : x<8) (y k : Nat) (u : 4≤k) :
    H (x ^^^ (y <<< k)) =
      H x ^^^ (((y <<< 2) ^^^ ((y <<< 1) ||| y)) <<< (k-2)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [H,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
    ge_iff_le]
  by_cases h : i<k-2
  · simp [show ¬k-2≤i by omega,show ¬k≤i by omega,
      show ¬k≤1+i by omega,show ¬k≤2+i by omega]
  change x<2^3 at e
  have b : x.testBit (1+i)=false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le e
    (Nat.pow_le_pow_right (by decide) (by omega)))
  have c : x.testBit (2+i)=false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le e
    (Nat.pow_le_pow_right (by decide) (by omega)))
  simp only [b,c,Bool.false_xor,Bool.false_or,Bool.xor_false,decide_eq_true (show k-2≤i by omega),
    Bool.true_and,show 2≤i-(k-2) ↔ k≤i by omega,show 1≤i-(k-2) ↔ k≤1+i by omega,
    show 2+i-k=i-(k-2) by omega,show i-(k-2)-2=i-k by omega,show i-(k-2)-1=1+i-k by omega,
    decide_eq_true (show k≤2+i by omega), Bool.xor_assoc]

variable {T t : Nat}

theorem separate (a b : Bool) (l : t<T) :
    power t (east T a b)=car b t ^^^ (pulse a t <<< (2*(T-t))) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have bound : car b t<8 := by unfold car;split <;> cases b <;> decide
    rw [power_plus,ih (by omega)]
    change H _=_
    rw [split bound _ _ (by omega),carH,pulse,show 2*(T-t)-2=2*(T-(t+1)) by omega]

theorem symbol (a b : Bool) (l : t<T) :
    let v := power t (east T a b)
    v.testBit 0=decide (t%2=1) ∧ (v.testBit 0 || v.testBit 1)=true := by
  dsimp only
  rw [separate a b l]
  simp only [Nat.testBit_xor,Nat.testBit_shiftLeft,
    decide_eq_false (show ¬0≥2*(T-t) by omega),decide_eq_false (show ¬1≥2*(T-t) by omega),
    Bool.false_and,Bool.xor_false]
  unfold car
  split
  · rw [decide_eq_false (by omega : ¬t%2=1)]
    cases b <;> decide
  rw [decide_eq_true (by omega : t%2=1)]
  cases b <;> decide

private theorem spin (x : Nat) :
    (((x <<< 2) ^^^ ((x <<< 1) ||| x))%2^8)=
    ((((x%2^8) <<< 2) ^^^ (((x%2^8) <<< 1) ||| (x%2^8)))%2^8) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,Nat.testBit_xor,Nat.testBit_or]
  by_cases h : i<8
  · simp [h,show i-1<8 by omega,show i-2<8 by omega]
  simp [h]

theorem tip (a : Bool) (e : 2≤t) :
    pulse a t%2^8=(if a then if t%2=0 then 19 else 123 else 0) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases u : t<2
    · rw [show t=1 by omega]
      cases a <;> decide
    rw [pulse,spin,ih (by omega)]
    cases a
    · simp
    simp only [if_true]
    split <;> split <;> first | omega | decide

def result (a b : Bool) : Nat := if a then (if b then 23 else 16) else (if b then 6 else 2)

theorem collision (a b : Bool) (l : 4≤T) (e : T%2=0) :
    power T (east T a b)%2^8=result a b := by
  let t := T-1
  have q : T=t+1 := by unfold t;omega
  have j : power T (east T a b)=H (power t (east T a b)) := by
    conv => lhs;arg 1;rw [q]
    rw [power_plus]
    rfl
  rw [j,separate a b (show t<T by omega),show 2*(T-t)=2 by omega]
  have z : (car b t ^^^ (pulse a t <<< 2))%2^10=
      (car b t ^^^ ((pulse a t%2^8) <<< 2))%2^10 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,Nat.testBit_xor]
    by_cases h : i<10
    · simp [h,show i-2<8 by omega]
    simp [h]
  rw [H_low (m:=8) (by decide : 8+2≤10) z,tip a (by omega)]
  unfold car
  rw [if_neg (show ¬t%2=0 by omega),if_neg (show ¬t%2=0 by omega)]
  cases a <;> cases b <;> decide

end Rule30.DoubleRelay.Bobbin.Track.Post.Glint.Meet
