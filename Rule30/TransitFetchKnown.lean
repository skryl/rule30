import Rule30.TransitFetchCarrier

/-!
Two bit masks give sufficient conditions for a literal one or off.
Each implication is independent, so two unset bits specify no
condition. The update adds a known 1 and a complemented input bit.
-/
namespace Rule30.Transit.Fetch

structure Masks where
  high : Nat
  low : Nat

namespace Masks

def ok (p q x : Bool) := (p=true → x=true) ∧ (q=true → x=false)

def At (s : Masks) (j : Nat) (b : Bool) :=
  ok (s.high.testBit j) (s.low.testBit j) b

def Align (s : Masks) (x : Row) (t : Nat) :=
  ∀ j, s.At j (lane x t (j+3))

def insert (s : Masks) (b : Bool) : Masks :=
  ⟨(s.high <<< 2) ||| (if b then 1 else 3), (s.low <<< 2) ||| (if b then 2 else 0)⟩

def gate (s : Masks) : Masks :=
  let one := (s.high >>> 1) ||| (s.high >>> 2)
  let off := (s.low >>> 1) &&& (s.low >>> 2)
  ⟨(s.high &&& off) ||| (s.low &&& one),
   (s.low &&& off) ||| (s.high &&& one)⟩

def next (s : Masks) (b : Bool) := (s.insert b).gate

variable {s : Masks} {x : Row} {t : Nat} {b : Bool}

theorem empty (x : Row) (t : Nat) : Align ⟨0,0⟩ x t := by
  intro j; simp [At,ok]

theorem transfer (j : Nat) (b : Bool) : (s.insert b).At (j+2)=(s.At j) := by
  have z (d : Nat) (l : d<4) : d.testBit (j+2)=false := by
    apply Nat.testBit_lt_two_pow
    exact Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide : 0<2) (show 2≤j+2 by omega))
  funext a
  cases b <;> simp [At,insert,Nat.testBit_or,Nat.testBit_shiftLeft,z 3 (by decide),
    z 1 (by decide),z 2 (by decide)]

theorem inserted (h : s.Align x t) (l : lane x t 1=true) (r : lane x t 2=(!b)) :
    ∀ i, (s.insert b).At i (lane x t (i+1)) := by
  intro i
  match i with
  | 0 =>
    rw [l]
    cases b <;> simp [insert,At,ok,Nat.testBit_or,Nat.testBit_shiftLeft]
  | 1 =>
    rw [r]
    cases b <;> simp [insert,At,ok,Nat.testBit_or,Nat.testBit_shiftLeft]
    decide
  | i+2 =>
    rw [transfer]
    exact h i

theorem truth : ∀ p q x r s y u v z : Bool,
    ok p q x → ok r s y → ok u v z →
    ok ((p && (s && v)) || (q && (r || u))) ((q && (s && v)) || (p && (r || u)))
      (localRule x y z) := by unfold ok; decide

theorem step (h : s.Align x t) (l : lane x t 1=true) (r : lane x t 2=(!b)) :
    (s.next b).Align x (t+1) := by
  intro j
  have a := inserted h l r
  rw [advance x t (j+1)]
  simp only [next,gate,At,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,
    Nat.add_comm 1 j,Nat.add_comm 2 j]
  exact truth _ _ _ _ _ _ _ _ _ (a j) (a (j+1)) (a (j+2))

end Masks
end Rule30.Transit.Fetch
