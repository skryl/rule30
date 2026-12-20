import Rule30.HiddenTilePaceCold

/-!
Two independently installed instructions on a period-34 field.
Only the effective pair at the eastern edge enters a western region.
A pulse has three possible phases relative to this idle field.
-/
namespace Rule30.HiddenFollow.Phase
open HiddenTile
open Ruler (frame)

def pair (p : Nat) := (0x8333b83bf8fbb333b >>> (2*(p%34)))%4
def eff (p : Nat) := p%4 ||| (2*(p%2))
def Border (x : Row) (j : Int) (p : Nat) := ∃ q, Strip x j 2 q ∧ eff q=pair p

def span (b : Bool) := if b then 1194 else 837

def plate : Bool → Nat
  | false =>
    0x14c826d26c168274aea7a008959cf837abbdf3efae2b3f02f15aba285537f913dbb4a9c0f911858ceb6942fff06614049921af4e726830425ff11d1295ca4a387d91d8fda2aeb1960f69971d993b273d87174bf387247da5b82e3f605ee1791a2e0115a38fdabedf0f
  | true =>
    0x29904da4d82d04e95d4f40112b39f06f577be7df5c567e05e2b57450aa6ff227b7695381f2230b19d6d285ffe0bcb11283140d66f0646ee0eea60cf3fd229628ec5ed39ebf2434efd672ed1f0e4147b13981b2ff9c513e66387ec5595076990d79bbaade9374379c60513c3b94d91d8fda2aeb1960f69971d993b273d87174bf387247da5b82e3f605ee1791a2e0115a38fdabedf0f

def layer (b : Bool) : Nat → Nat
  | 0 => plate b
  | t+1 => tick (2^(span b)*pair t+layer b t)%2^(span b)

def body (b : Bool) (p : Nat) := layer b (p%34)

inductive State where
  | base | low | high
  deriving DecidableEq

namespace State

def phase : State → Nat
  | base => 4
  | low => 18
  | high => 30

def width : State → Nat
  | base => 38
  | low => 20
  | high => 49

def code : State → Nat
  | base => 0x2c9a2eabc6
  | low => 0xb8c32
  | high => 0x1673a767abd58

def next (s : State) (b : Bool) := if s=high then base else if b then high else low

def delay (s : State) := if s=high then 34 else 0

def fixed (b : Bool) := if b then 871 else 633

def cost (s : State) (b : Bool) := fixed b+s.delay+(s.next b).phase-s.phase

def On (s : State) (x : Row) (j : Int) := Strip x j s.width s.code

theorem cycle (s : State) (b : Bool) : (s.phase+13+s.cost b)%34=(s.next b).phase%34 := by
  cases s <;> cases b <;> decide

theorem active (s : State) : eff s.code≠pair s.phase ∧ 2≤s.width := by
  cases s <;> decide

theorem On.breaks {s : State} {x : Row} {j : Int} (h : s.On x j) :
    ¬Border x j s.phase := by
  rintro ⟨q,u,d⟩
  have e : q%4=s.code%4 := by
    change q%2^2=s.code%2^2
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases l : i<2
    · rw [←u _ l,←h _ (Nat.lt_of_lt_of_le l s.active.2)]
    simp [l]
  apply s.active.1
  rw [←d,eff,eff,e,show q%2=s.code%2 by omega]

end State

end Rule30.HiddenFollow.Phase
