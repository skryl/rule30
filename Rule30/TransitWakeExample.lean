import Rule30.TransitWakeCarry

/-!
The blank-tail calibration agrees with the existing Clock.Tap
addresses. For the period-28 installation, two short certificates
locate the first writable cells. The finite checks only identify
the addresses. The general results give indefinite reuse.
-/
namespace Rule30.Transit.Wake
open Carrier (ray background)
open Commands (Op)
open Register (inject)

theorem calibrated_clock {x : Row} {i j : Nat} (e : Center.Edge x 0)
    (h : Clock.Tap x (2^i) j) : tap x 0 i=j := by
  let t := (j-1)*2^i
  have a : Closed (ray x t) (2^i) (j-1 : Int) := by
    unfold Closed
    rw [← Carrier.add]
    exact h.prior
  have f := h.flip (t+2^i) (Nat.le_add_right _ _)
  exact (certificate e a (by rw [f];simp)).1.symm

theorem counter (i : Nat) : tap Counter.one 0 i=Counter.tap i :=
  calibrated_clock Center.single (Counter.clock i)

namespace Example

def port (t : Nat) := Commands.pair (ray background (t%4)) 0

def packed : Nat → Nat
  | 0 => 0
  | t+1 =>
    let z := inject (packed t) (port t)
    z ^^^ ((z >>> 1) ||| (z >>> 2))

theorem input (t : Nat) : port t=Commands.pair (ray seed t) 0 := by
  have u := (seed.mark.after t).left
  rw [Nat.zero_add] at u
  have v := cycle (t%4) (t/4)
  rw [Nat.mod_add_div] at v
  rw [port,← v,Commands.pair,Commands.pair,u _ (by decide),u _ (by decide)]

private theorem padded (x : Row) (r : Nat) (q : Op) (h : ∀ j : Nat, r.testBit j=x (j+1))
    (e : q=Commands.pair x 0) (j : Nat) : (inject r q).testBit j=x (j-1 : Int) := by
  have sm : q.1.toNat+2*q.2.toNat<2^2 := by cases q with | mk u v => cases u <;> cases v <;> decide
  rw [inject,Nat.testBit_or,Nat.testBit_shiftLeft]
  match j with
  | 0 =>
    rw [e]
    simp [Commands.pair,Nat.testBit_zero,Bool.toNat]
    cases x (-1) <;> decide
  | 1 =>
    rw [e]
    simp [Commands.pair]
    cases h1 : x (-1) <;> cases h2 : x 0 <;> decide
  | j+2 =>
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le sm
      (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [show (j:Int)+2-1=j+1 by omega,h j]

theorem bit (t j : Nat) : (packed t).testBit j=ray seed t (j+1) := by
  induction t generalizing j with
  | zero => rw [start,seed,if_neg (by omega),packed,Nat.zero_testBit]
  | succ t ih =>
    rw [packed,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
      padded _ _ _ ih (input t),padded _ _ _ ih (input t),padded _ _ _ ih (input t),
      Carrier.advance]
    simp [localRule]
    congr 2 <;> first | omega | (congr 1 <;> omega)

def test (t p j : Nat) :=
  ((packed t ^^^ packed (t+p)) &&& (2^(j-1)-1))=0 ∧
    (packed (t+p+p)).testBit (j-1)≠(packed (t+p)).testBit (j-1)

instance (t p j : Nat) : Decidable (test t p j) := by unfold test;infer_instance

theorem address {t i j : Nat} (lo : 0<j) (f : test t (clock i) j) : site i=j := by
  have eq : Closed (ray seed t) (clock i) (↑j-1) := by
    intro k l
    by_cases low : k≤0
    · exact (seed.mark.after t).base (p:=clock i) (Nat.dvd_mul_right ..) k low
    have e := congrArg (fun r => Nat.testBit r (k-1).toNat) f.1
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
      decide_eq_true (show (k-1).toNat<j-1 by omega),Bool.and_true,Nat.zero_testBit,bit,
      show (↑(k-1).toNat:Int)+1=k by omega] at e
    rw [← Carrier.add]
    exact (show ∀ a b : Bool, (a ^^ b)=false → b=a by decide) _ _ e
  have mismatch := f.2
  rw [bit,bit,show (↑(j-1:Nat):Int)+1=j by omega] at mismatch
  have g : Rail (ray seed t) (clock i) j := by
    apply resolve eq (clock.pos _)
    intro q
    rw [Carrier.add,Carrier.add] at mismatch
    exact mismatch (q _ (Int.le_refl _))
  exact (seed.mark.index g).symm

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1500000 in
theorem cells : site 0=30 ∧ site 1=118 :=
  ⟨address (t:=32) (j:=30) (by decide) (by decide +kernel),
    address (t:=147) (j:=118) (by decide) (by decide +kernel)⟩

theorem space (i : Nat) : 15≤site i := by
  cases i with
  | zero => rw [cells.1];decide
  | succ i =>
    have g : site 0<site (i+1) := seed.mark.lower (by omega)
    rw [cells.1] at g
    omega

end Example
end Rule30.Transit.Wake
