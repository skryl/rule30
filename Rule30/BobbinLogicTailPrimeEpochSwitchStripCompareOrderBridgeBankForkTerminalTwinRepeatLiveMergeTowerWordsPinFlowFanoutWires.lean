import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowFanoutSmall

/-! Forty-four explicit receivers. A complete prefix return
after 16 ticks certifies all visits with only two finite
checks per input. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Fanout
open Carrier (ray Agree)
open Clock (Returns)
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

def sites : List Nat :=
  [82,177,231,237,245,277,282,290,297,308,419,476,506,562,570,610,876,977,
   1103,1132,1161,1179,1200,1216,1273,1309,1314,1329,1350,1389,1407,1459,
   1470,1485,1491,1513,1561,1589,1640,1647,1686,1749,1860,1954]

def outlet (i : Nat) := sites.getD i 0

theorem bounds : ∀i : Fin 44,82≤outlet i.val ∧ outlet i.val≤1954 := by decide +kernel

theorem successive : ∀i : Fin 43,outlet i.val+4≤outlet (i.val+1) := by decide +kernel

theorem apart {i j : Nat} (h : i<j) (l : j<44) : outlet i+4≤outlet j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have a : outlet j+4≤outlet (j+1) := successive ⟨j,by omega⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|e
    · exact a
    have v := ih e (by omega)
    omega

def good (b : Bool) (j : Nat) :=
  let w := evolve (seed b) 2706
  (w.testBit (j-2) == b) && (w.testBit (j-1) == b) && w.testBit j

theorem verified : ∀b : Bool,∀i : Fin 44,good b (outlet i.val)=true := by decide +kernel

theorem cycle (b : Bool) : Returns (patch b) 1954 2706 16 := by
  have v : word (seed b) (2706+16) 1955=word (seed b) 2706 1955 := by
    cases b <;> decide +kernel
  exact Fork.returns v

theorem witness (b : Bool) (i : Fin 44) (n : Nat) :
    let u := 2706+16*n
    let j : Int := outlet i.val
    ray (patch b) u (j-2)=b ∧ ray (patch b) u (j-1)=b ∧
    ray (patch b) u j=true ∧ ray (patch b) (u+1) j=(!b) := by
  intro u j
  have l := bounds i
  have e := verified b i
  simp only [good,Bool.and_eq_true,beq_iff_eq] at e
  have r := (cycle b).times n
  unfold u j
  rw [Carrier.advance,r _ (by omega),r _ (by omega),r _ (by omega),
    show (↑(outlet i.val):Int)-2=↑(outlet i.val-2:Nat) by omega,
    show (↑(outlet i.val):Int)-1=↑(outlet i.val-1:Nat) by omega,
    patch,atRay,atRay,atRay,e.1.1,e.1.2,e.2]
  simp [localRule]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Fanout
