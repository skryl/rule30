import Rule30.WatchHeadRatesAmounts

/-!
In every four visits the upper amounts gain two each. The lower
amounts gain one and three in an order determined by the upper
register. At every intermediate visit each amount is either the
integer part of its average or one more. Its parity decides which.
-/
namespace Rule30.HeadRates
open HeadSplit (odd)

namespace Bits

variable (b : Bits) (i : Lane)

theorem plus (n k : Nat) :
    (b.travel n).travel k=b.travel (n+k) ∧
    b.spent i (n+k)=b.spent i n+(b.travel n).spent i k := by
  induction k with
  | zero => simp [travel,spent]
  | succ k ih =>
    rw [←Nat.add_assoc,travel,travel,ih.1]
    simp only [spent,ih.1,ih.2,Nat.add_assoc]
    trivial

set_option maxHeartbeats 1200000 in
private theorem table :
    ∀ x y q r s : Bool, let b := Bits.mk x y q r s
      ∀ i : Lane, b.spent i 4=b.rate i ∧
      ∀ j : Fin 4, b.rate i*j.val/4≤b.spent i j.val ∧
        b.spent i j.val≤b.rate i*j.val/4+1 := by
  decide +kernel

theorem four (n : Nat) : b.spent i (4*n)=b.rate i*n := by
  have h (a : Bits) : a.spent i 4=a.rate i := (table a.x a.y a.q a.r a.s i).1
  induction n with
  | zero => simp [spent]
  | succ n ih =>
    rw [Nat.mul_succ,(b.plus i _ _).2,ih,h,(b.stable _).2,Nat.mul_succ]

theorem estimate (n : Nat) :
    b.rate i*n/4≤b.spent i n ∧ b.spent i n≤b.rate i*n/4+1 := by
  let k := n/4
  let j : Fin 4 := ⟨n%4,by omega⟩
  have eq : n=4*k+j.val := by change n=4*(n/4)+n%4;omega
  have tail (a : Bits) : a.rate i*j.val/4≤a.spent i j.val ∧
      a.spent i j.val≤a.rate i*j.val/4+1 := (table a.x a.y a.q a.r a.s i).2 j
  have h := tail (b.travel (4*k))
  rw [(b.stable _).2] at h
  have p : b.rate i*n=b.rate i*k*4+b.rate i*j.val := by
    rw [eq,Nat.mul_add,Nat.mul_comm 4 k,←Nat.mul_assoc]
  rw [p,eq,(b.plus i _ _).2,b.four]
  omega

end Bits

def round (a : Nat) (p : Bool) := a+(odd a ^^ p).toNat

theorem corrected {a b : Nat} (lo : a≤b) (hi : b≤a+1) :
    round a (odd b)=b := by
  by_cases e : b=a
  · simp [round,e]
  rw [show b=a+1 by omega,round,HeadSplit.parity]
  cases odd a <;> rfl

namespace State
variable (s : State) (n : Nat) (i : Lane)

theorem growth : (s.visit (4*n)).a i=s.a i+s.bits.rate i*n := by
  rw [(s.trajectory _).2,s.bits.four]

theorem unbounded : s.a i+n≤(s.visit (4*n)).a i := by
  rw [s.growth]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_left n (s.bits.bounds i).1) _

theorem decode :
    let b := (s.visit n).bits
    round (s.a i+b.rate i*n/4) (b.atLane i)=(s.visit n).a i := by
  dsimp only
  have h := s.bits.estimate i n
  rw [(s.visit n).parity,(s.trajectory n).1,(s.bits.stable _).2,(s.trajectory n).2]
  exact corrected (by omega) (by omega)

end State
end Rule30.HeadRates
