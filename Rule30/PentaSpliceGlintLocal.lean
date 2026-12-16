import Rule30.PentaSpliceChimeVerdict

/-! Certify a cursor whose entire observation and motion come
from the same five consecutive sites. A three-tick right-edge
bound is used for coverage. Intervening rows are checked too. -/
namespace Rule30.Penta.Splice.Glint
open Packet Plan.Packed
open Center.Reverse (word)
set_option Elab.async false
variable {x : Row} {t n a m s : Nat} {j : Int} {d : Bool}

structure Device where
  home : Nat
  lookup : Nat
  pattern : Nat

namespace Device

def stride (u : Device) (v : Nat) := u.lookup.testBit v
def flag (u : Device) (v : Nat) := v==u.pattern

def pointer (u : Device) (m : Nat → Row) : Nat → Int
  | 0 => -↑u.home
  | t+1 =>
    let j := u.pointer m t
    j-↑(u.stride (word (m t) j 5)).toNat

def alarm (u : Device) (m : Nat → Row) (t : Nat) :=
  u.flag (word (m t) (u.pointer m t) 5)

theorem unit (u : Device) (m : Nat → Row) (t : Nat) :
    u.pointer m (t+1)=u.pointer m t ∨ u.pointer m (t+1)=u.pointer m t-1 := by
  rw [pointer]
  cases q : u.stride (word (m t) (u.pointer m t) 5) <;> simp

end Device

/-- Expected trajectory and report tick. Proof parameters only. -/
structure Plan extends Device where
  path : Nat
  pulse : Nat

namespace Plan
variable {r : Plan}

def steps (r : Plan) : Nat → Nat
  | 0 => 0
  | t+1 => r.steps t+(r.path.testBit t).toNat

def seat (r : Plan) (t : Nat) : Int := -↑r.home-↑(r.steps t)
def off (r : Plan) (t : Nat) := 111-(r.home+r.steps t+t)
def hit (r : Plan) (d : Bool) (t : Nat) := d && (t==r.pulse)
def Correct (r : Plan) (d : Bool) (x : Row) (t : Nat) :=
  let v := word x (r.seat t) 5
  r.stride v=r.path.testBit t ∧ r.flag v=r.hit d t

private def drop (n a : Nat) := if a.testBit (n-1) then 1 else 2

private theorem advance (h : Has x j n a) :
    Has (Rule30.step x) (j+1) (n-drop n a) (update 1 a) := by
  intro i hi
  unfold drop at hi
  by_cases e : i+2<n
  · exact h.after (m:=n-2) 1 (by omega) i (by omega)
  split at hi
  next g =>
    have q : a.testBit (i+1)=true := by rw [show i+1=n-1 by omega];exact g
    have eq := update_bit (L:=1) (i:=i) (j:=0) a
    simp only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero,h i (by omega),q,localRule,Bool.true_or] at eq
    have u := (h (i+1) (by omega)).symm.trans q
    rw [eq,Rule30.step,localRule,show j+1+↑i=j+↑(i+1:Nat) by omega,u,
      show j+↑(i+1:Nat)-1=j+↑i by omega,Bool.true_or]
  next => omega

private def test (r : Plan) (d : Bool) (t n a : Nat) :=
  let v := (a >>> r.off t) &&& ones 5
  decide (r.home+r.steps t+t≤111) && decide (r.off t+5≤n) &&
    (r.stride v==r.path.testBit t) && (r.flag v==r.hit d t)

private def left (a n : Nat) := loss ((a >>> (n-6)) &&& 63)

/-- Check all ticks in a block of length 3k+1. -/
def check (r : Plan) (d : Bool) (t n a : Nat) : Nat → Bool
  | 0 => test r d t n a
  | m+1 =>
    let b := update 1 a
    let v := n-drop n a
    test r d t n a && test r d (t+1) v b &&
      test r d (t+2) (v-drop v b) (update 1 b) &&
      decide (6≤n) && decide (left a n≤n) &&
      check r d (t+3) (n-left a n) (evolve (a &&& ones n) 3) m

private theorem value (h : Has x (-111+↑t) n a) (u : r.home+r.steps t+t≤111)
    (q : r.off t+5≤n) :
    word x (r.seat t) 5=(a >>> r.off t) &&& ones 5 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,ones_bit]
  by_cases l : i<5
  · rw [Center.word_bit _ _ l,decide_eq_true l,Bool.and_true,
      Nat.testBit_shiftRight,h _ (by omega)]
    congr 1
    unfold seat off
    omega
  rw [decide_eq_false l,Bool.and_false]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..)
    (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem localTick (h : Has x (-111+↑t) n a) (g : test r d t n a=true) :
    r.Correct d x t := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at g
  obtain ⟨⟨⟨p,q⟩,u⟩,v⟩ := g
  simp only [Correct,value h p q]
  exact ⟨u,v⟩

theorem sound (h : Has x (-111+↑t) n a) (g : check r d t n a m=true)
    (l : s≤3*m) : r.Correct d (run x s) (t+s) := by
  induction m generalizing x t n a s with
  | zero =>
    rw [show s=0 by omega,run,Nat.add_zero]
    exact localTick h g
  | succ m ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨⟨⟨⟨p,q⟩,u⟩,v⟩,w⟩,e⟩ := g
    rcases (show s=0 ∨ s=1 ∨ s=2 ∨ 3≤s by omega) with rfl|rfl|rfl|b
    · exact localTick h p
    · have z := advance h
      rw [show (-111:Int)+↑t+1= -111+↑(t+1:Nat) by omega] at z
      exact localTick z q
    · have z := advance (advance h)
      rw [show (-111:Int)+↑t+1+1= -111+↑(t+2:Nat) by omega] at z
      exact localTick z u
    have z := h.three (m:=n-left a n) v (by change n-left a n+left a n≤n;omega)
    rw [show (-111:Int)+↑t+3= -111+↑(t+3:Nat) by omega] at z
    rw [show s=3+(s-3) by omega,run_add,←Nat.add_assoc]
    exact ih z e (by omega)

end Plan
end Rule30.Penta.Splice.Glint
