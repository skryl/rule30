import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnStore

/-!
Align the reference phase while preserving every earlier command and sample.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- Add at most three identity instructions to align the tick phase.
The padding does not depend on any input values. -/
def total (s m U : Nat) := m+(s+length m+4-U%4)%4

def pad (f : Plan) (m : Nat) : Plan := fun j => if j<m then f j else id

def endAt (s m U : Nat) := s+length (total s m U)

theorem bound (s m U : Nat) :
    m≤total s m U ∧ total s m U≤m+3 ∧ U%4=endAt s m U%4 := by
  unfold endAt total length
  omega

theorem padded (b : Bool) (f : Plan) (m j : Nat) :
    result b (pad f m) j=result b f (min j m) := by
  induction j with
  | zero => rw [show min 0 m=0 by omega];rfl
  | succ j ih =>
    rw [result,pad,ih]
    by_cases h : j<m
    · rw [if_pos h,show min j m=j by omega,show min (j+1) m=j+1 by omega,result]
    rw [if_neg h,show min j m=m by omega,show min (j+1) m=m by omega];rfl

theorem before {m s U j : Nat} (a : j≤m) : s+length j≤endAt s m U := by
  have q := (bound s m U).1
  unfold endAt length
  omega

theorem blockKept (y x : Row) (z o d : Int) {t k : Nat} (U : Nat) (h : k≤t) :
    block (restart y x z o d t U) z d k=block y z d k := by
  unfold block
  rw [keep _ _ _ _ _ _ _ _ _ (by omega),keep _ _ _ _ _ _ _ _ _ (by omega),
    keep _ _ _ _ _ _ _ _ _ (by omega),keep _ _ _ _ _ _ _ _ _ (by omega)]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return
