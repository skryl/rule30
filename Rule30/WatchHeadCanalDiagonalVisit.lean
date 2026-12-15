import Rule30.WatchHeadCanalDiagonalScan

/-! Record the constraints on a short moving prefix for n+1 steps.
The two rows compared at the tap need only agree to its east. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier.Diagonal
open Ruler (frame)
open Flare.Coast
open Center.Reverse (word short)
open Watched.Control.Motion.Vault.Ray (hop)

open Center (word_bit)

theorem reversed {x y : Row} {r : Int} (h : Rightmost y x r) {w : Nat} (l : 0<w) :
    word y r w=word x r w ^^^ 1 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor,show 1=2^0 by decide,Nat.testBit_two_pow]
  by_cases a : k<w
  · rw [word_bit _ _ a,word_bit _ _ a]
    by_cases z : k=0
    · subst k
      rw [Int.natCast_zero,Int.add_zero,decide_eq_true rfl,Bool.xor_true]
      exact Bool.eq_not_of_ne h.1
    rw [decide_eq_false (by omega),Bool.xor_false,h.2 _ (by omega)]
  have d : 2^w≤2^k := Nat.pow_le_pow_right (by decide) (show w≤k by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) d),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) d),
    decide_eq_false (by omega)]
  rfl

def visit : Nat → Nat → Nat → Bool
  | 0,i,z => possible plate i (z%4)
  | n+1,i,z => possible plate i (z%4) &&
      visit n ((i+493)%533) (hop z%2^(2*n+2))


theorem visits {x : Row} {r p : Int} {A D t : Nat}
    (a : Track x r p A D) (n : Nat) (l : A≤t) (u : t+n+1≤D) :
    visit n ((p-40*↑t)%533).toNat (word (frame x t) r (2*n+2))=true := by
  induction n generalizing t with
  | zero =>
    rw [visit,show 4=2^2 by decide,trimmed _ _ (by decide)]
    exact permitted a l (by omega)
  | succ n ih =>
    rw [visit,show 4=2^2 by decide,trimmed _ _ (by omega),permitted a l (by omega),Bool.true_and]
    rw [show 2*(n+1)+2=2*n+2+2 by omega,←forward,
      show (((p-40*↑t)%533).toNat+493)%533=((p-40*↑(t+1:Nat))%533).toNat by omega]
    exact ih (by omega) (by omega)

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

theorem narrow : ∀ z : Fin 64,
    (visit 2 159 z.val && visit 2 211 (z.val ^^^ 1))=false := by decide +kernel

theorem long : ∀ z : Fin 1024,
    (visit 4 156 z.val && visit 4 421 (z.val ^^^ 1))=false := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier.Diagonal
