import Rule30.BobbinLogicDepthCarryResult
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchConcurrent

/-! The first launch that reads a strictly deeper record is the next reset. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
open Carrier (ray)
open Range (Admits Pulse Inputs)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

open Depth.Trace Depth.Trace.Launch

def resetTick (k n : Nat) := beginAt k n + period k

theorem scale (k j : Nat) : period (k+j) = period k * 2^j := by
  rw [period,period,Nat.pow_add,← Nat.mul_assoc]

theorem above (k n : Nat) :
    ∃ j m : Nat, k < j ∧ resetTick k n = beginAt j m := by
  obtain ⟨a,m,e⟩ := factor (n+1) (by omega)
  refine ⟨k+1+a,m,by omega,?_⟩
  rw [resetTick,beginAt,beginAt,scale (k+1),Nat.mul_assoc,← e,double,
    Nat.add_mul,← Nat.mul_succ,show (2*n+1).succ=(n+1)+(n+1) by omega,Nat.mul_add]

theorem between {j k m n : Nat} (l : beginAt k n < beginAt j m)
    (u : beginAt j m < resetTick k n) : j < k := by
  by_cases b : j < k
  · exact b
  let c := 2^(j-k)*(2*m+1)
  have g : beginAt j m = period k*c := by
    unfold c
    rw [beginAt,← Nat.mul_assoc,← scale,Nat.add_sub_of_le (by omega : k ≤ j)]
  rw [g,beginAt] at l
  rw [g,resetTick,beginAt,← Nat.mul_succ] at u
  have h := Nat.lt_of_mul_lt_mul_left l
  have a := Nat.lt_of_mul_lt_mul_left u
  omega

def Beyond (s t q : Nat) :=
  ∃ u, Seen q u ∧ Launch.distance s t < Launch.distance q u

theorem nextDeeper (k n : Nat) :
    Beyond (beginAt k n) (Launch.duration k) (resetTick k n) ∧
      ∀ q, beginAt k n < q → Beyond (beginAt k n) (Launch.duration k) q → resetTick k n ≤ q := by
  constructor
  · obtain ⟨j,m,h,e⟩ := above k n
    rw [e]
    exact ⟨Launch.duration j,(event _ _).mpr (Launch.first j m),by
      rw [(selected k n).2,(selected j m).2];exact increase false false h⟩
  rintro q l ⟨u,h,v⟩
  obtain ⟨j,m,rfl,rfl⟩ := (classify _ _).mp ((event _ _).mp h)
  rw [(selected k n).2,(selected j m).2] at v
  by_cases a : beginAt j m < resetTick k n
  · have f := increase false false (between l a)
    omega
  omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
