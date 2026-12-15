import Rule30.WatchHeadCanalChimeResult

/-! A code over three independent choices. Every command in the
prefix misses a reserved oscillator phase. The first command after
it always sees this phase. The proof works modulo thirteen. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Lead
open Compass.Pulse (Word)

inductive Letter where
  | quiet | near | far
  deriving DecidableEq

def unitWord (d : Letter) := [false,decide (d=.far),decide (d=.near),false]
def unitCode (d : Letter) := unitWord d ++ unitWord d ++ unitWord d
def tag := unitWord .near ++ unitWord .near ++ unitWord .far
def lead : List Letter → Word
  | [] => tag
  | d::xs => unitCode d ++ lead xs
def input (xs : List Letter) (a : Bool) := lead xs ++ [a]

def span : Word → Nat
  | [] => 0
  | d::xs => (if d then 1 else 3)+2*span xs
def partialSpan (w : Word) (i : Nat) := span (w.take i)
def commandTime (xs : List Letter) (i : Nat) := 2*partialSpan (lead xs) i
def rank (xs : List Letter) := span (lead xs)
def elapsed (xs : List Letter) := 2*rank xs
def count (xs : List Letter) := (lead xs).length

theorem spanAppend (u v : Word) : span (u++v)=span u+2^u.length*span v := by
  induction u with
  | nil => simp [span]
  | cons b w ih =>
    rw [List.cons_append,span,span,ih,List.length_cons,Nat.pow_succ',Nat.mul_assoc]
    omega

theorem cost (u v : Word) :
    Binary.age 0 (u++v)+span u=Binary.age u.length v := by
  induction u with
  | nil => rfl
  | cons b w ih =>
    simp only [Binary.age,Nat.pow_zero,Nat.one_mul] at ih ⊢
    rw [List.cons_append,Binary.body,span,List.length_cons,Nat.pow_succ',Nat.mul_assoc]
    cases b <;> simp [Bool.toNat] <;> omega

theorem compact (xs : List Letter) : count xs=12*xs.length+12 := by
  induction xs with
  | nil => rfl
  | cons d xs ih =>
    rw [count,lead,List.length_append,show (unitCode d).length=12 by rfl,←count,ih,
      List.length_cons]
    omega

theorem scale (d : Letter) (xs : List Letter) :
    rank (d::xs)=span (unitCode d)+4096*rank xs :=
  by rw [rank,lead,spanAppend,show (unitCode d).length=12 by rfl,show (2:Nat)^12=4096 by decide,rank]

theorem residues (d : Letter) : 2*span (unitCode d)%13=0 ∧ 2^(unitCode d).length%13=1 ∧
    ∀i<(unitCode d).length,2*partialSpan (unitCode d) i%13≠7 := by
  have z : 2*span (unitCode d)%13=0 ∧ 2^(unitCode d).length%13=1 ∧
      ∀i : Fin 12,2*partialSpan (unitCode d) i.val%13≠7 := by
    cases d <;> decide +kernel
  exact ⟨z.1,z.2.1,fun i l => z.2.2 ⟨i,l⟩⟩

private theorem joined (a b : Nat) (h : 2*a%13=0) :
    2*(a+4096*b)%13=2*b%13 := by
  rw [Nat.mul_add,Nat.mul_left_comm 2 4096 b,Nat.add_mod,h,Nat.zero_add,Nat.mod_mod,
    Nat.mul_mod,show (4096:Nat)%13=1 by decide,Nat.one_mul,Nat.mod_mod]

theorem gate (xs : List Letter) :
    elapsed xs%13=7 ∧ ∀i<count xs,commandTime xs i%13≠7 := by
  induction xs with
  | nil =>
    have h : ∀i : Fin 12,commandTime [] i.val%13≠7 := by decide +kernel
    exact ⟨by decide +kernel,fun i l => h ⟨i,l⟩⟩
  | cons d xs ih =>
    obtain ⟨u,_,w⟩ := residues d
    constructor
    · rw [elapsed,scale,joined _ _ u]
      exact ih.1
    intro i l
    rw [count,lead,List.length_append] at l
    rw [commandTime,partialSpan,lead]
    by_cases p : i<(unitCode d).length
    · rw [List.take_append_of_le_length (Nat.le_of_lt p)]
      exact w _ p
    rw [List.take_append_eq_append_take,List.take_of_length_le (Nat.le_of_not_lt p),spanAppend,
      show (unitCode d).length=12 by rfl,show (2:Nat)^12=4096 by decide]
    have r := ih.2 (i-(unitCode d).length) (by unfold count;omega)
    unfold commandTime partialSpan at r
    rw [show (unitCode d).length=12 by rfl] at r
    rw [joined _ _ u]
    exact r

theorem digits {p q : Letter} (z : span (unitCode p)%4096=span (unitCode q)%4096) :
    p=q := by
  revert z
  cases p <;> cases q <;> decide +kernel

theorem recover (xs ys : List Letter) (z : rank xs=rank ys) : xs=ys := by
  have hi : rank []=11125 := by decide +kernel
  have h (p : Letter) : 10101≤span (unitCode p) := by cases p <;> decide +kernel
  have g (z : List Letter) : 10101≤rank z := by
    cases z with
    | nil => omega
    | cons d u => rw [scale];have := h d;omega
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons q ys => rw [scale] at z;have := g ys;omega
  | cons p xs ih =>
    rw [scale] at z
    cases ys with
    | nil => have := g xs;omega
    | cons q ys =>
      rw [scale] at z
      obtain rfl : p=q := digits (by
        have t := congrArg (·%4096) z
        dsimp only at t
        rwa [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at t)
      rw [ih ys (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Lead
