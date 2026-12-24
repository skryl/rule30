import Rule30.BobbinRelayRailTwinStageTurnGatedParityBankRank

/-!
Direct certificates for the first four taps. The higher taps sit beyond the original parity receiver.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def packed := 0x5555555555555558f155555555555555555556ecbf5171df
def word (r : Nat) := Repeat.manyBits (train pulse [] r) packed

theorem digits (i : Nat) (h : i<192) : seed i=packed.testBit i := by
  have g : ∀n : Fin 192,seed n.val=packed.testBit n.val := by decide +kernel
  exact g ⟨i,h⟩

theorem actual (r i : Nat) (h : i<192) : cycle r i=(word r).testBit i := by
  rw [cycle,fillLocalMany digits _ _ h,Repeat.many_ok,word]

theorem chart {m j : Nat} (l : j<192)
    (a : word (2^m)%2^j=packed%2^j)
    (b : (word (2^m)).testBit j≠packed.testBit j) :
    tap m=j := by
  apply (first m).only
  refine ⟨?_,by rw [actual _ j l,digits _ l];exact b⟩
  intro i h
  rw [actual _ i (by omega),digits _ (by omega)]
  have f := congrArg (fun z => Nat.testBit z i) a
  simpa only [Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and] using f

theorem zero : tap 0=33 := chart (by decide) (by decide +kernel) (by decide +kernel)
theorem one : tap 1=123 := chart (by decide) (by decide +kernel) (by decide +kernel)
theorem two : tap 2=124 := chart (by decide) (by decide +kernel) (by decide +kernel)
theorem three : tap 3=126 := chart (by decide) (by decide +kernel) (by decide +kernel)

theorem deep {m : Nat} (h : 1≤m) : 123≤tap m := by
  rw [←one]
  exact monotone h

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
