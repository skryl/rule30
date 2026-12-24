import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightEntryTails

/-!
The entire eastern word entering a continuation is known and preserves arbitrary additional data.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Entry
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def input (n : Nat) (u v z : Bool) (w : Nat) :=
  join 1 (16*n+6) (join 1 (16*n) (frontWord u z) (pulseWord v false)) w

def stored (n : Nat) (u v z : Bool) (w : Nat) := evolve (input n u v z w) (8*n)

theorem feed (n : Nat) (u v z : Bool) (p : Nat → Bool) (w i : Nat) :
    (input n u v z w).testBit i=row n u v z p w.testBit (start n+↑i) := by
  let q := join 1 (16*n) (frontWord u z) (pulseWord v false)
  by_cases a : i<16*n+6
  · rw [(loaded n u v z p w.testBit).2 i a,lane]
    have g := join_left (L:=1) (j:=0) (x:=q) (y:=w) (by decide) a
    simp only [bit,Nat.one_mul,Nat.add_zero] at g
    rw [input,g]
    by_cases b : i<16*n
    · rw [if_pos b]
      have e := join_left (L:=1) (j:=0) (x:=frontWord u z) (y:=pulseWord v false)
        (by decide) b
      simp only [bit,Nat.one_mul,Nat.add_zero] at e
      exact e
    rw [if_neg b]
    have e := join_right (L:=1) (j:=0) (x:=frontWord u z) (y:=pulseWord v false)
      (show 16*n≤i by omega)
    simp only [bit,Nat.one_mul,Nat.add_zero] at e
    exact e
  have g := join_right (L:=1) (j:=0) (x:=q) (y:=w) (show 16*n+6≤i by omega)
  simp only [bit,Nat.one_mul,Nat.add_zero] at g
  rw [show start n+↑i=7*↑n+6+↑(i-(16*n+6):Nat) by unfold start;omega,beyond]
  exact g

theorem captured (n : Nat) (u v z : Bool) (p : Nat → Bool) (w : Nat) :
    East (Rule30.run (row n u v z p w.testBit) (8*n)) (-↑n) (stored n u v z w) := by
  intro i
  have g := clock _ _ _ (i+16*n+1) (fun j _ => feed n u v z p w j) (8*n) i (by omega)
  rw [show start n+↑i+↑(8*n:Nat)= -↑n+↑i by unfold start;omega] at g
  exact g.symm

theorem keeps {n w r : Nat} {u v z : Bool}
    (g : stored n u v z w=stored n u v z r) : w=r := by
  have a := undoEvolve _ g
  apply Nat.eq_of_testBit_eq
  intro i
  let q := join 1 (16*n) (frontWord u z) (pulseWord v false)
  change join 1 (16*n+6) q w=join 1 (16*n+6) q r at a
  have h := join_right (L:=1) (j:=0) (x:=q) (y:=w)
    (show 16*n+6≤i+(16*n+6) by omega)
  rw [a,join_right (by omega)] at h
  simp only [bit,Nat.one_mul,Nat.add_zero,Nat.add_sub_cancel] at h
  exact h.symm

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Entry
