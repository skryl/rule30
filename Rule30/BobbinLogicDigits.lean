import Rule30.BobbinLogicDialCarry

/-! A binary queue as two exact, nonliteral counters. The first has a
terminal digit two and bias one. The second is the place value of that
terminal digit. Popping the head uses only nonnegative arithmetic and
one exact division by five in each register. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Quinary
open HiddenTile.Ivy.Fifo (Word takeOne)
set_option Elab.async false

def digits : Word → Nat
  | [] => 2
  | b :: w => b.toNat + 5 * digits w

def first (w : Word) := 1 + digits w
def place (w : Word) := 5 ^ w.length

/-- The increase in an empty digit string upon appending the word. -/
def increment : Word → Nat
  | [] => 0
  | b :: w => (8 + b.toNat) + 5 * increment w

theorem biased (w : Word) : digits w = 2 + increment w := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [digits,increment,ih]; omega

theorem place_cons (b : Bool) (w : Word) : place (b::w) = 5*place w := by
  rw [place,place,List.length_cons,Nat.pow_succ,Nat.mul_comm]

theorem place_append (u v : Word) : place (u++v) = place v * place u := by
  rw [place,place,place,List.length_append,Nat.pow_add,Nat.mul_comm]

theorem appended (u v : Word) : digits (u++v) = digits u + increment v * place u := by
  induction u with
  | nil => rw [List.nil_append,show place [] = 1 by rfl,Nat.mul_one,biased v]; rfl
  | cons b u ih =>
    rw [List.cons_append,digits,digits,ih,place_cons,Nat.mul_left_comm (increment v)]
    omega

theorem one (b : Bool) (w : Word) :
    phase (first (b::w)) = (if b then 2 else 1) := by
  apply Fin.ext
  cases b <;> simp [first,digits,phase,Nat.add_mul_mod_self_left] <;> omega

theorem empty (w : Word) : phase (first w) = 3 ↔ w = [] := by
  cases w with
  | nil => exact iff_of_true rfl rfl
  | cons b w => rw [one]; cases b <;> simp

theorem injective {u v : Word} (e : first u = first v) : u = v := by
  induction u generalizing v with
  | nil => exact ((empty v).mp (by rw [←e];rfl)).symm
  | cons b u ih =>
    cases v with
    | nil => exact (List.cons_ne_nil _ _ ((empty _).mp (by rw [e];rfl))).elim
    | cons c v =>
      have h := congrArg phase e
      rw [one,one] at h
      have f : b = c := (show ∀ x y : Bool,
        (if x then (2 : Digit) else 1) = (if y then 2 else 1) → x = y by decide) b c h
      subst c
      rw [first,first,digits,digits] at e
      exact congrArg (List.cons b) (ih (by unfold first; omega))

def factor (a : Word) (p : Digit) := if p = 2 then increment a else 0
def add (p : Digit) := if p = 3 then 12 else if p = 2 then 3 else 4
def scale (a : Word) (p : Digit) := if p = 2 then place a else 1
def pad (p : Digit) := if p = 3 then 4 else 0

theorem next_first (a w : Word) :
    first w + factor a (phase (first w)) * place w + add (phase (first w)) =
      5 * first (takeOne a w) := by
  cases w with
  | nil => rfl
  | cons b w =>
    rw [one,place_cons]
    cases b
    · simp [factor,add,takeOne,first,digits]
      omega
    · simp only [if_true, factor,add,takeOne,first,digits,appended,
        show (2 : Digit) ≠ 3 by decide, if_false, Bool.toNat_true]
      rw [Nat.mul_left_comm (increment a)]
      omega

theorem next_place (a w : Word) :
    scale a (phase (first w)) * place w + pad (phase (first w)) =
      5 * place (takeOne a w) := by
  cases w with
  | nil => rfl
  | cons b w =>
    rw [one,place_cons]
    cases b
    · simp [scale,pad,takeOne]
    · simp only [if_true,scale,pad,takeOne,place_append,show (2 : Digit) ≠ 3 by decide,
        if_false,Nat.add_zero]
      rw [Nat.mul_left_comm]

end Rule30.ForwardLoom.Bobbin.Fifo.Quinary
