import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightEntryResult

/-!
A single distant cell is the entire eastern operand. The two arithmetic controls sit opposite it across blank space.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Entry
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

theorem atStart (n : Nat) (b : 0<n) (u v z : Bool) (p e : Nat → Bool) :
    let x := row n u v z p e
    x (-9*↑n)=(u ^^ z) ∧ x (-9*↑n+1)= !u ∧
    (∀i : Int,-9*↑n+2≤i → i<7*↑n → x i=false) ∧ x (7*↑n)= !v ∧
    (∀i : Int,7*↑n<i → i<7*↑n+6 → x i=false) := by
  have g := (loaded n u v z p e).2
  have f := approach g 0 (by omega)
  rw [Rule30.run,show start n+↑(0:Nat)= -9*↑n by unfold start at *;omega] at f
  refine ⟨f.1,f.2,?_,?_,?_⟩
  · intro i l r
    have q := empty g 0 (i-start n).toNat (by unfold start at *;omega) (by unfold start at *;omega)
    rw [Rule30.run,show start n+↑(0:Nat)+↑(i-start n).toNat=i by unfold start at *;omega] at q
    exact q
  · have q := g (16*n) (by omega)
    rw [show start n+↑(16*n:Nat)=7*↑n by unfold start at *;omega,lane,if_neg (by omega),Nat.sub_self] at q
    rw [q]
    cases v <;> decide
  intro i l r
  rw [row,if_neg (by unfold start at *;omega),if_pos r,lane,if_neg (by unfold start at *;omega)]
  have t : 1≤(i-start n).toNat-16*n := by unfold start at *;omega
  have h : pulseWord v false<2^1 := by cases v <;> decide
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) t))

theorem together (n : Nat) (u z : Bool) (p e : Nat → Bool) (i : Int) (a : i≠7*↑n) :
    row n u false z p e i=row n u true z p e i := by
  rw [row,row]
  by_cases b : i<start n
  · rw [if_pos b,if_pos b]
  rw [if_neg b,if_neg b]
  by_cases h : i<7*↑n+6
  · rw [if_pos h,if_pos h,lane,lane]
    by_cases g : (i-start n).toNat<16*n
    · rw [if_pos g,if_pos g]
    have t : 1≤(i-start n).toNat-16*n := by unfold start at *;omega
    have q (v : Bool) : (pulseWord v false).testBit ((i-start n).toNat-16*n)=false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
        (show pulseWord v false<2^1 by cases v <;> decide) (Nat.pow_le_pow_right (by decide) t))
    rw [if_neg g,if_neg g,q,q]
  rw [if_neg h,if_neg h]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Entry
