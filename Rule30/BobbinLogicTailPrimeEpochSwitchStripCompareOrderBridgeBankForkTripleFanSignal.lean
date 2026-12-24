import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanAddress

/-! The extra phase is exactly 16 times the complement of C.
Its size does not depend on either control input. The old bit
alternates each visit and both controlling cells repeat. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Packed
open Carrier (ray)
open Phase.Arc (delay)
set_option maxRecDepth 4800
set_option maxHeartbeats 1200000

def row (r s c : Bool) := if c then layout r s else ray (layout r s) 16

def pulse (r s : Bool) := !(r && !s)

def arrival (k : Nat) := 220501+16*k

def prior (c : Bool) (k : Nat) := c ^^ decide (k%2=1)

theorem finite (r s c : Bool) (i : Int) (l : i<0 ∨ 69<i) : row r s c i=false := by
  cases c
  · rcases l with a|a
    · exact ((root r s).after 16).blank _ a
    exact blank r s 16 i (by omega)
  exact Fan.finite _ _ _ (by omega)

theorem atBase (r s : Bool) :
    source (layout r s) 176789 87867=pulse r s ∧
    ray (layout r s) 176789 (↑(87867:Nat)-1)=false ∧
    Trio.bit (layout r s) 87867 176789=true ∧
    Trio.bit (layout r s) 87867 (176789+16)=false := by
  have g := extract.2 r s
  simp only [pass,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',high,
    read _ 87865 (by decide),read _ 87866 (by decide),read _ 87867 (by decide)] at g
  rw [source,Trio.bit,Trio.bit,layout,Phase.Arc.atTime,Phase.Arc.atTime,
    show 176789+delay 4 r s=176768+(21+delay 4 r s) by omega,
    show 176789+16+delay 4 r s=176768+(21+delay 4 r s+16) by omega]
  exact ⟨g.1.1.1,g.1.1.2,g.1.2,g.2⟩

theorem clock (r s : Bool) (k : Nat) :
    source (layout r s) (arrival k) 87867=pulse r s ∧
    ray (layout r s) (arrival k) (↑(87867:Nat)-1)=false ∧
    Trio.bit (layout r s) 87867 (arrival k)=prior true k := by
  obtain ⟨a,b,c,d⟩ := atBase r s
  unfold source Trio.bit layout at *
  rw [Phase.Arc.atTime] at a b c d ⊢
  have e : arrival k+delay 4 r s=176789+delay 4 r s+16*(2732+k) := by unfold arrival;omega
  have p := (prefixCycle.later (show 176768≤176789+delay 4 r s by omega)).times (2732+k)
  rw [e]
  refine ⟨(p _ (by decide)).trans a,(p _ (by decide)).trans b,?_⟩
  by_cases o : k%2=1
  · have q := (fullCycle.later (show 176768≤176789+16+delay 4 r s by omega)).times (1366+k/2)
    rw [show 176789+delay 4 r s+16*(2732+k)=176789+16+delay 4 r s+32*(1366+k/2) by omega,
      q _ (by decide),d,prior,decide_eq_true o]
    rfl
  have q := (fullCycle.later (show 176768≤176789+delay 4 r s by omega)).times (1366+k/2)
  rw [show 176789+delay 4 r s+16*(2732+k)=176789+delay 4 r s+32*(1366+k/2) by omega,
    q _ (by decide),c,prior,decide_eq_false o]
  rfl

theorem receives (r s c : Bool) (k : Nat) :
    source (row r s c) (arrival k) 87867=pulse r s ∧
    ray (row r s c) (arrival k) (↑(87867:Nat)-1)=false ∧
    Trio.bit (row r s c) 87867 (arrival k)=prior c k := by
  cases c
  · simp only [source,Trio.bit,row,Bool.false_eq_true,if_false,←Carrier.add,
      show 16+arrival k=arrival (k+1) by unfold arrival;omega]
    have g : prior false k=prior true (k+1) := by
      by_cases h : k%2=1
      · rw [prior,prior,decide_eq_true h,decide_eq_false (by omega)]
        rfl
      rw [prior,prior,decide_eq_false h,decide_eq_true (by omega)]
      rfl
    rw [g]
    exact clock r s (k+1)
  exact clock r s k

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Packed
