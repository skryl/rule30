import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankShieldPacked

/-! The first two tap addresses and the absence of any intermediate
permanently low guard. Kernel-checked masks use just 168 steps. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Shield
open Carrier (ray)
open Plan.Packed (ones ones_bit)

private theorem tapAt (i s j : Nat) (r : Clock.Returns seed j s (span i))
    (h : (pack (s+span i+span i)).testBit j ≠ (pack (s+span i)).testBit j) :
    tap i=j+1 := by
  apply (clock defect i).found (lapse i) (s:=s)
  · rw [Int.natCast_succ,Int.add_sub_cancel]
    exact r
  rwa [Int.natCast_succ,packed,packed]

theorem firstRank : tap 0=30 :=
  tapAt 0 32 29 firstPass (by decide +kernel)

theorem secondRank : tap 1=118 :=
  tapAt 1 152 117 secondPass (by decide +kernel)

private theorem waitFormula (n : Nat) : waitAt n=(tap (n+1)-1)*span (n+1) := rfl

theorem firstWait : waitAt 0=936 := by
  rw [waitFormula, Nat.zero_add, secondRank]
  rfl

def active := pack 152 ||| pack 153 ||| pack 154 ||| pack 155 |||
  pack 156 ||| pack 157 ||| pack 158 ||| pack 159

theorem cover (j : Nat) (lo : 30≤j) (hi : j<117) :
    active.testBit (j-1)=true := by
  have a : (active >>> 29) &&& ones 87=ones 87 := by decide +kernel
  have f := congrArg (fun v : Nat => v.testBit (j-30)) a
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,ones_bit,
    decide_eq_true (by omega : j-30<87),Bool.and_true] at f
  rw [show j-1=29+(j-30) by omega]
  exact f

theorem firstStop : stop 0=117 := by
  have a := (found 0).1
  have b := (found 0).2.1
  rw [firstRank] at a
  rw [secondRank] at b
  by_cases e : stop 0<117
  · have f (s : Nat) (l : 152≤s) : (pack s).testBit (stop 0-1)=false := by
      have g := ((secondPass.later l).times 98) (stop 0) (by omega)
      rw [←packed,show (↑(stop 0-1:Nat):Int)+1=↑(stop 0) by omega,←g]
      exact guard _ _ (by rw [firstWait];omega)
    have h := cover _ a e
    simp only [active,Nat.testBit_or,f 152 (by decide),f 153 (by decide),f 154 (by decide),
      f 155 (by decide),f 156 (by decide),f 157 (by decide),f 158 (by decide),f 159 (by decide),
      Bool.false_or] at h
    exact False.elim ((by decide : false≠true) h)
  omega

theorem firstGate : gate 0=118 := by rw [gate,firstStop]

theorem firstDelay : delay 0=1632 := by
  rw [delay,firstWait,firstStop,firstRank]
  rfl

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Shield
