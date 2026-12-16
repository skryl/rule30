import Rule30.TrackQuorumTripleSignal
import Rule30.TrackPairReadClock

/-! The arithmetic Wide address satisfies the period bound.
Apply the three-state observer without calibration of individual
rays. No interpreted marker is inserted into the sampled stream. -/
namespace Rule30.TrackQuorum.Triple
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
open TrackPairRead (Serial.epoch)
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1850000

theorem highRay (p : CTS.Program) (t : Nat) :
    (panel p).tap (2*stage t)<TrackPairRead.Wide.ray p t := by
  let q := panel p
  let z := TrackPairRead.Serial.label q (TrackPairRead.Serial.epoch t)
  have d := TrackPairRead.Serial.deep q (2*stage t)
  have u : q.tap (2*stage t)<q.source := by omega
  have n : q.tap (2*stage t)<TrackPairRead.Serial.nilRay p := by
    have g : q.source=(-2:Int) := rfl
    unfold TrackPairRead.Serial.nilRay Queue.stop
    omega
  rw [TrackPairRead.Wide.rayCorrect,TrackPairRead.Serial.ray]
  change q.tap _<TrackPairRead.Serial.select p t z
    (TrackPairRead.Serial.epoch t-TrackPairRead.Serial.base q z)
  unfold TrackPairRead.Serial.select
  split
  · exact u
  split
  · rename_i a
    have l : 3<t := by
      have b : 3≤TrackPairRead.Serial.beginAt p z := by
        have g := Nat.pow_pos (by decide : 0<4) (n:=TrackPairRead.Serial.base q z)
        change 3≤4^(TrackPairRead.Serial.base q z)*3
        omega
      obtain ⟨_,r,e|e⟩ := a
      · rw [e]
        exact Nat.le_trans (Nat.succ_le_succ b) (TrackPairRead.Serial.later r _ _)
      rw [e]
      exact Nat.le_trans (Nat.succ_le_succ b) (TrackPairRead.Serial.later r _ _)
    have h : (t/3).log2≤(t+1).log2 :=
      (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le (by omega)) (by omega))
    have f := (Nat.le_log2 (by omega : t+1≠0)).mpr (show 2^2≤t+1 by omega)
    have i : TrackPairRead.Serial.epoch t-TrackPairRead.Serial.base q z<2*stage t := by
      unfold TrackPairRead.Serial.epoch stage
      omega
    change q.tap _<q.source-↑(TrackPairRead.Serial.epoch t-TrackPairRead.Serial.base q z)-1
    omega
  exact n

theorem stable (p : CTS.Program) : Stable p (TrackPairRead.Wide.ray p) := by
  intro w t m
  rw [Queue.encoded,Queue.install,Queue.Panel.deck,(panel p).clock,(panel p).clock,
    ←Nat.add_assoc,show 4^stage t=2^(2*stage t) from (Nat.pow_mul 2 2 _).symm]
  exact (panel p).periodic _ _ _ _ (highRay p t)

def site (p : CTS.Program) := position p (TrackPairRead.Wide.ray p)
def trace (p : CTS.Program) (x : Row) := fun u => run x u (site p u)

theorem exactAt (p : CTS.Program) (w : Word) (u : Nat) :
    fires (trace p ((Queue.code p).row w)) u=true ↔
      ∃t,u=a p t ∧ TrackPairRead.Serial.fires (TrackPairRead.Wide.signal p ((Queue.code p).row w)) t=true :=
  transfer (stable p) w u

theorem resultAt (p : CTS.Program) (w : Word) (cut : Nat) :
    (∃u,cut<u ∧ fires (trace p ((Queue.code p).row w)) u=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨u,_,v⟩
    obtain ⟨t,_,h⟩ := (exactAt p w u).mp v
    have l : 0<t := by
      by_cases k : t=0
      · subst t;simp [TrackPairRead.Serial.fires,TrackPairRead.Serial.armed] at h
      omega
    rw [TrackPairRead.Wide.signalCorrect] at h
    exact (TrackPairRead.Serial.resultAt p w 0).mp ⟨t,l,h⟩
  intro h
  obtain ⟨t,l,v⟩ := (TrackPairRead.Serial.resultAt p w cut).mpr h
  rw [←TrackPairRead.Wide.signalCorrect] at v
  exact ⟨a p t,Nat.lt_trans l (time p t).1,(exactAt p w _).mpr ⟨t,rfl,v⟩⟩

theorem cm2 (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let X := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p s))
    (∃u,cut<u ∧ fires (trace Fixed.source X) u=true) ↔ Two.CM.Terminates p s :=
  (resultAt Fixed.source _ cut).trans ((Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
    ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

theorem twinCM (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let X := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    (∃u,cut<u ∧ fires (trace Twin.Fixed.program X) u=true) ↔ Two.CM.Terminates p s :=
  (resultAt Twin.Fixed.program _ cut).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

end Rule30.TrackQuorum.Triple
