import Rule30.SuccinctBalanceRead

/-! An ordinary binary address selects one stored bit through the
generated depletion time. Each digit is repeated its own binary weight,
including zero digits. Hence no address-dependent length or choice of
start position. The physical cost is exponential in the digit count. -/
namespace Rule30.Succinct.Charge
open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Rings.Pilot
open Route.Runner.Product
set_option Elab.async false
set_option maxHeartbeats 3000000

def value : List Bool → Nat
  | [] => 0
  | b::a => (if b then 2^a.length else 0)+value a

def address : List Bool → Word
  | [] => .lit []
  | b::a => .join (.copies (2^a.length) (.lit [b])) (address a)

theorem valid (a : List Bool) : value a<2^a.length := by
  induction a with
  | nil => decide
  | cons b a ih =>
    rw [value,List.length_cons,Nat.pow_succ]
    split <;> omega

theorem width (a : List Bool) : (address a).width+1=2^a.length := by
  induction a with
  | nil => rfl
  | cons b a ih =>
    rw [address,Word.width,Word.width,Word.width,List.length_cons,List.length_nil,
      Nat.zero_add,Nat.mul_one,List.length_cons,Nat.pow_succ]
    omega

theorem lengths (a : List Bool) :
    (address a).code.length=a.length*a.length+12*a.length+5 := by
  induction a with
  | nil => simp [address,Word.code,number_length,Nat.log2_zero]
  | cons b a ih =>
    rw [address,Word.code,List.length_cons,List.length_cons,List.length_append,
      (Word.exponent _ _).2,ih,
      show (Word.lit [b]).code.length=6 by simp [Word.code,number_length,show Nat.log2 1=0 from @Nat.log2_two_pow 0],
      List.length_cons,Nat.mul_succ (a.length+1) a.length,Nat.add_mul a.length 1 a.length,Nat.one_mul]
    omega

theorem weighted (a : List Bool) : (address a).expand.count true=value a := by
  induction a with
  | nil => rfl
  | cons b a ih =>
    rw [address,value,Word.expand,Word.expand,Word.expand,List.count_append,ih,
      ←LampStop.Carrier29.Rim.copies,LampStop.Carrier29.Rim.tally]
    cases b <;> simp

def board (v : Word) (a : List Bool) (b : Bool) := load v (address a) b

theorem firstAt (v : Word) (a : List Bool) (b : Bool) (t : Nat) :
    Tile.first (board v a b) t ↔ b=true ∧
      t=1025+14666*(26*(2^a.length-1)+value a) := by
  have h := width a
  rw [board,first,Balance.whenZero,Balance.count,Word.length,weighted,
    show (address a).width=2^a.length-1 by omega]

theorem result {v : Word} {a : List Bool} {b : Bool} {t : Nat}
    (h : Tile.first (board v a b) t) :
    let x := board v a b
    run x (t+3310) (-1556)=v.bit (value a) ∧
    run x (t+5390) (-2412)=(!run x (t+3310) (-1556)) ∧
    run x (t+8700) (-3499)=(!run x (t+3310) (-1556)) := by
  have e := selected (v:=v) (w:=address a) h
  rw [weighted] at e
  exact e

end Rule30.Succinct.Charge
