import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightRank

/-!
Bit-parallel columns for a bounded kernel proof of all 65,536 physical cones.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- Assignment j occupies lane j of each column. -/
def side := 65536

def striped (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let q := striped i n
    if i=n then ones (2^n) <<< (2^n) else join 1 (2^n) q q

theorem stripe (i n j : Nat) (a : i<n) (l : j<2^n) :
    (striped i n).testBit j=j.testBit i := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [Nat.pow_succ] at l
    rw [striped]
    by_cases b : i=n
    · subst i
      rw [if_pos rfl,Nat.testBit_shiftLeft,ones_bit,Nat.testBit]
      have e : j/2^n=if j<2^n then 0 else 1 := by
        split
        · exact Nat.div_eq_of_lt (by assumption)
        apply Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [Nat.shiftRight_eq_div_pow,e]
      split <;> simp [*,show j-2^n<2^n by omega] <;> omega
    rw [if_neg b]
    by_cases g : j<2^n
    · have t := join_left (L:=1) (j:=0) (x:=striped i n) (y:=striped i n) (by decide) g
      simp only [bit,Nat.one_mul,Nat.add_zero] at t
      exact t.trans (ih _ (by omega) g)
    have t := join_right (L:=1) (j:=0) (x:=striped i n) (y:=striped i n) (Nat.le_of_not_lt g)
    simp only [bit,Nat.one_mul,Nat.add_zero] at t
    have d : j%2^n=j-2^n := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [t,ih _ (by omega) (by omega),←d,Nat.testBit_mod_two_pow,decide_eq_true (show i<n by omega),
      Bool.true_and]

def bank (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => join side n (bank f n) (f n)

theorem bankBit (f : Nat → Nat) {j : Nat} (h : j<side) (n i : Nat) (a : i<n) :
    bit side (bank f n) i j=(f i).testBit j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [bank]
    by_cases g : i<n
    · rw [join_left h g,ih g]
    rw [join_right (by omega),show i=n by omega]
    simp only [bit,Nat.sub_self,Nat.mul_zero,Nat.zero_add]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
