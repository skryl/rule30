import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightEntryFlight

/-!
At any positive separation the front pair and distant pulse form a half adder with optional carry complement.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Entry
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def arithmetic (u v z : Bool) :=
  ((u && v) ^^ z).toNat + 2*(u ^^ v).toNat + 16*(!v).toNat

variable {x : Row} {a : Int} {n : Nat} {u v z r : Bool}

theorem shrinks (h : Gap x a (n+1) u v z r) (b : 0<n) :
    Gap (Rule30.run x 8) (a+8) n u v z true := by
  intro i l
  rw [lane]
  by_cases q : i<16*n
  · rw [if_pos q]
    exact moving h 8 i (by omega)
  rw [if_neg q,show i=16*n+(i-16*n) by omega,wave h b _ (by omega),Nat.add_sub_cancel_left]

theorem meets : ∀u v z r : Bool,
    evolve (join 1 16 (frontWord u z) (pulseWord v r)) 8%64=arithmetic u v z := by
  decide +kernel

theorem finalEight (h : Gap x a 1 u v z r) :
    word (Rule30.run x 8) (a+8) 6=arithmetic u v z := by
  let w := join 1 16 (frontWord u z) (pulseWord v r)
  have g (j : Nat) (l : j<22) : w.testBit j=x (a+↑j) := by
    rw [h _ (by omega),lane,Nat.mul_one]
    by_cases e : j<16
    · have q := join_left (L:=1) (j:=0) (x:=frontWord u z) (y:=pulseWord v r)
        (by decide) e
      simp only [bit,Nat.one_mul,Nat.add_zero] at q
      rw [if_pos e]
      exact q
    have q := join_right (L:=1) (j:=0) (x:=frontWord u z) (y:=pulseWord v r)
      (show 16≤j by omega)
    simp only [bit,Nat.one_mul,Nat.add_zero] at q
    rw [if_neg e]
    exact q
  rw [←meets u v z r]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [word,pack_bit,show 64=2^6 from rfl,Nat.testBit_mod_two_pow]
  by_cases l : i<6
  · rw [decide_eq_true l,Bool.true_and,Bool.true_and,show a+8+↑i=a+↑i+↑(8:Nat) by omega]
    exact (clock _ _ _ _ g 8 i (by omega)).symm
  rw [decide_eq_false l,Bool.false_and,Bool.false_and]

theorem encounter (h : Gap x a n u v z r) (b : 0<n) :
    word (Rule30.run x (8*n)) (a+↑(8*n:Nat)) 6=arithmetic u v z := by
  induction n generalizing a x r with
  | zero => omega
  | succ n ih =>
    by_cases e : n=0
    · subst n
      exact finalEight h
    rw [show 8*(n+1)=8+8*n by omega,Rule30.run_add,
      show a+↑(8+8*n:Nat)=a+8+↑(8*n:Nat) by omega]
    exact ih (shrinks h (by omega)) (by omega)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Entry
