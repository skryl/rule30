import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightEntryPlace

/-!
All finite programs share the original period-65 background and a blank east.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Entry
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

theorem many (n : Nat) : Rule30.run (band 0) (8*n)=band (-↑n) := by
  induction n with
  | zero => simp [Rule30.run]
  | succ n ih =>
    rw [Nat.mul_succ,Rule30.run_add,ih,backBand,show -(↑n:Int)-1= -↑(n+1:Nat) by omega]

/-- The same absolute periodic band works for every distance,
instruction sequence, input pair, polarity and trailing word. -/
theorem patch (n : Nat) (b : 0<n) (u v z : Bool) (cs : List Op) (e : Nat → Bool) :
    Same (row n u v z (profile cs) e) (band 0) (-6-545*(↑n+↑cs.length)) := by
  have g := bounded cs (entry n b u v z (profile cs) e).1
  rw [←many n] at g
  have a := reverseTail (8*n) g
  rw [show (-6:Int)-545*(↑n+↑cs.length)= -↑n-6-545*↑cs.length-68*↑(8*n:Nat) by omega]
  exact a

theorem blank (n : Nat) (u v z : Bool) (p : Nat → Bool) (w : Nat) (i : Int)
    (g : 7*↑n+6+↑w≤i) :
    row n u v z p w.testBit i=false := by
  rw [row,if_neg (by unfold start;omega),if_neg (by omega)]
  have h : w≤(i-7*↑n-6).toNat := by omega
  exact Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt h Nat.lt_two_pow_self)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Entry
