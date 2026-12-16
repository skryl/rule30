import Rule30.TrackQuorumRawState
import Rule30.TrackQuorumFast

/-! A prescribed site at every ordinary tick, with no clock input
to the detector. The path still depends on absolute time and on
the fixed program, and still uses finite, unbounded calibration. -/
namespace Rule30.TrackQuorum.Raw
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackPairRead.Serial (ready)
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

def clock (p : CTS.Program) : Clock := fun t =>
  if t%3=1 then .data (Fast.ray p t)
  else if ready p (Fast.label t) ∧ (t=Fast.first (Fast.label t) ∨ t=Fast.last (Fast.label t))
    then .high else .low

def path (p : CTS.Program) := position p (clock p)
def trace (p : CTS.Program) (x : Row) (u : Nat) := run x u (path p u)

theorem valid (p : CTS.Program) : Valid (clock p) := by
  intro t d e
  unfold clock at e
  split at e
  · assumption
  split at e <;> contradiction

theorem alignment (p : CTS.Program) (w : Word) :
    strobed p (clock p) ((Queue.code p).row w)=Fast.signal p ((Queue.code p).row w) := by
  funext t
  rw [strobed,clock]
  split
  · rfl
  rename_i l
  split
  · rename_i h
    exact (Fast.marker w h.1 h.2).symm
  rename_i g
  symm
  apply Bool.eq_false_iff.mpr
  intro a
  obtain ⟨r,b|b|b⟩ := Fast.classify a
  · exact g ⟨r,.inl b⟩
  · exact g ⟨r,.inr b⟩
  exact l (Fast.middle b).2.2

theorem timing (p : CTS.Program) (w : Word) (u : Nat) :
    fires (trace p ((Queue.code p).row w)) u=true ↔
      ∃t,u=stride p*t+1 ∧ TrackPairRead.Serial.fires (Fast.signal p ((Queue.code p).row w)) t=true := by
  rw [←alignment p w]
  exact exact p w (valid p) u

theorem byDate (p : CTS.Program) (w : Word) (n : Nat) :
    (∃u,u<stride p*Fast.deadline n ∧ fires (trace p ((Queue.code p).row w)) u=true) ↔
      ∃k,k≤n ∧ CTS.halted (iterateSource CTS.next (CTS.initial p w) k) := by
  rw [←Fast.byDate]
  have h := enough p
  constructor
  · rintro ⟨u,l,g⟩
    obtain ⟨t,rfl,v⟩ := (timing p w u).mp g
    exact ⟨t,Nat.lt_of_mul_lt_mul_left (by omega : stride p*t<stride p*Fast.deadline n),v⟩
  rintro ⟨t,l,g⟩
  have b := Nat.mul_le_mul_left (stride p) (show t+1≤Fast.deadline n from l)
  rw [Nat.mul_succ] at b
  exact ⟨stride p*t+1,by omega,(timing p w _).mpr ⟨t,rfl,g⟩⟩

theorem resultAt (p : CTS.Program) (w : Word) (cut : Nat) :
    (∃u,cut<u ∧ fires (trace p ((Queue.code p).row w)) u=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨u,_,g⟩
    obtain ⟨t,_,v⟩ := (timing p w u).mp g
    exact (Phase.result p w).mp ⟨_,(Fast.recover ((TrackPairRead.Serial.report _ _).mp v)).2⟩
  intro g
  obtain ⟨t,l,v⟩ := (Fast.resultAt p w cut).mpr g
  have b := Nat.le_mul_of_pos_left t (show 0<stride p by have := enough p;omega)
  exact ⟨stride p*t+1,by omega,(timing p w _).mpr ⟨t,rfl,v⟩⟩

theorem cm2 (p : Two.CM.Table) (c : Two.CM.State) (cut : Nat) :
    let X := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p c))
    (∃u,cut<u ∧ fires (trace Fixed.source X) u=true) ↔ Two.CM.Terminates p c :=
  (resultAt Fixed.source _ cut).trans ((Fixed.correct (Two.CM.program p) (Two.CM.start p c)).trans
    ((Two.CM.correct p c).trans (Two.CM.partialRun p c)))

theorem twinCM (p : Two.CM.Table) (c : Two.CM.State) (cut : Nat) :
    let X := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p c)
    (∃u,cut<u ∧ fires (trace Twin.Fixed.program X) u=true) ↔ Two.CM.Terminates p c :=
  (resultAt Twin.Fixed.program _ cut).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p c)).trans
      ((Two.CM.correct p c).trans (Two.CM.partialRun p c)))

end Rule30.TrackQuorum.Raw
