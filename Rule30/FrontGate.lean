import Rule30.FrontFresh

/-!
Two raw inputs on a fixed phase of the same background. The first
occupies the X wire. With the second on Y the traveling front emits
an implication. Moving just that input two sites left gives NAND.
-/
namespace Rule30.Rotor.Front.Gate
open Ruler

def seed (remote x y : Bool) : Row := fun j =>
  if j= -17 then x else if j= -18 then !remote && y else
  if j= -20 then remote && y else frame start 9 j

def result (remote x y : Bool) :=
  if remote then !(x && y) else x || !y

theorem direct (m x y : Bool) :
    seed m x y (-17)=x ∧ seed m x y (if m then -20 else -18)=y ∧
    seed m x y (if m then -18 else -20)=false := by
  cases m <;> simp [seed]

theorem fixed (m x y : Bool) (j : Int) (a : j≠ -17) (b : j≠ -18) (c : j≠ -20) :
    seed m x y j=frame start 9 j := by simp [seed,a,b,c]

theorem tails (m x y : Bool) (j : Int) :
    (j< -20 → seed m x y j=frame ground 9 j) ∧ (0≤j → seed m x y j=false) := by
  constructor <;> intro h <;> rw [fixed _ _ _ _ (by omega) (by omega) (by omega)]
  · exact before (by omega)
  rw [right _ _ h];exact if_neg (by omega)

theorem baseline : seed false true true=frame start 9 := by
  funext j
  by_cases h : j= -17
  · rw [h,seed,if_pos rfl];exact congrFun source_values.1 (-17)
  by_cases q : j= -18
  · rw [q,seed,if_neg (by decide),if_pos rfl,show frame start 9 (-18)=_ from
      packed.after 9 4732]
    decide +kernel
  by_cases z : j= -20
  · rw [z,seed,if_neg (by decide),if_neg (by decide),if_pos rfl,
      show frame start 9 (-20)=_ from packed.after 9 4730]
    decide +kernel
  exact fixed _ _ _ _ h q z

def data (m x y : Bool) :=
  evolve stock 9 ^^^ ((!x).toNat <<< 4733) ^^^ ((!( !m && y)).toNat <<< 4732) ^^^
    ((m && y).toNat <<< 4730)

set_option exponentiation.threshold 4800
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000

private theorem single (b : Bool) (k i : Nat) (ne : i≠k) :
    (b.toNat <<< k).testBit i=false := by
  by_cases l : i<k
  · rw [Nat.testBit_shiftLeft,decide_eq_false (by omega),Bool.false_and]
  apply Nat.testBit_lt_two_pow
  rw [Nat.shiftLeft_eq]
  apply Nat.lt_of_le_of_lt _ (Nat.pow_lt_pow_of_lt (a:=2) (n:=k) (by decide) (by omega))
  simpa using Nat.mul_le_mul_right (2^k) (Bool.toNat_le b)

theorem packed_input (m x y : Bool) : Packed (seed m x y) (-4750) (data m x y) := by
  intro i
  by_cases a : i=4733
  · subst i
    rw [show (-4750:Int)+↑(4733:Nat)= -17 by decide,(direct m x y).1]
    decide +revert +kernel
  by_cases b : i=4732
  · subst i
    rw [show (-4750:Int)+↑(4732:Nat)= -18 by decide,seed,if_neg (by decide),if_pos rfl]
    decide +revert +kernel
  by_cases c : i=4730
  · subst i
    rw [show (-4750:Int)+↑(4730:Nat)= -20 by decide,seed,if_neg (by decide),
      if_neg (by decide),if_pos rfl]
    decide +revert +kernel
  rw [fixed _ _ _ _ (by omega) (by omega) (by omega),data,Nat.testBit_xor,
    Nat.testBit_xor,Nat.testBit_xor,single _ _ _ a,single _ _ _ b,single _ _ _ c,
    Bool.xor_false,Bool.xor_false,Bool.xor_false,packed.after _ _]

private def witness (m x y : Bool) :=
  if y then if m then if x then 25 else 71 else if x then 25 else 60
  else if x then 46 else 25

private def Test (m x y : Bool) :=
  let z := evolve (data m x y) 1941 >>> (if result m x y then 0 else 19)
  LowEq (evolve stock 1950) z 2333 ∧
    witness m x y<init.count ∧ (z >>> 2333) &&& mask init.width=init.word (witness m x y)

private instance (m x y : Bool) : Decidable (Test m x y) := by unfold Test;infer_instance

private theorem table (m x y : Bool) : Test m x y := by decide +revert +kernel

theorem launch (m x y : Bool) :
    Live (shift (frame (seed m x y) 1941) (offset (result m x y))) := by
  obtain ⟨a,b,c⟩ := table m x y
  let d : Nat := if result m x y then 0 else 19
  have e : offset (result m x y)=(d:Int) := by unfold offset d;split <;> rfl
  have l : d≤19 := by unfold d;split <;> decide
  rw [e]
  refine ⟨?_,legal.2.1,_,b,?_⟩
  · intro j h
    rw [shift]
    by_cases low : j< -4750
    · have q : frame (seed m x y) 1941 (j+d)=frame (frame start 9) 1941 (j+d) :=
        light_cone (fun k _ hi => fixed _ _ _ _ (by omega) (by omega) (by omega))
      rw [q,← add,show 9+1941=1950 by rfl,base,before (by omega),before (by omega)]
      unfold d
      split
      · simp
      exact (phase19 _ _).symm
    have q := a.read (j+4750).toNat (by omega)
    change (evolve stock 1950).testBit _=((evolve (data m x y) 1941) >>> d).testBit _ at q
    rw [Nat.testBit_shiftRight,← initial _,← (packed_input _ _ _).after _ _,
      show -4750+↑(j+4750).toNat=j by omega,
      show -4750+↑(d+(j+4750).toNat:Nat)=j+d by omega] at q
    exact q
  intro i hi
  change ((evolve (data m x y) 1941 >>> d) >>> 2333) &&& mask init.width=_ at c
  rw [shift,← c,Nat.testBit_and,show mask init.width=Rule30.Plan.Packed.ones _ by rfl,
    Rule30.Plan.Packed.ones_bit,decide_eq_true hi,Bool.and_true,Nat.testBit_shiftRight,
    Nat.testBit_shiftRight,← (packed_input _ _ _).after _ _,
    show -4750+↑(d+(2333+i):Nat)= (-2417:Int)+i+d by omega]

end Rule30.Rotor.Front.Gate
