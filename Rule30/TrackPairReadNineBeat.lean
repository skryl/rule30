import Rule30.TrackPairReadNineProgression
import Rule30.TrackPairReadNineBounds

/-! Every alarm gives an observable upper bound for a fresh reader's
wait for the next alarm, with no knowledge of a termination witness.
The bound concerns successive reports, never the first report. -/
namespace Rule30.TrackPairRead.Nine
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
open Single (span finish Begins)
open TrackFlag.Walk (date plan valid wins ticket revisit edge epoch within period spacious)
open TrackFlag.Glide (P)
set_option Elab.async false
set_option maxHeartbeats 2100000

variable {p : CTS.Program} {w z : Word} {i k c e f t : Nat}

def heard (x : Nat → Bool) (c s : Nat) := Shift.hit table (listenFrom x c) (s-c)=true

theorem heardTrue {x : Nat → Bool} (h : heard x c t) :
    c<t ∧ Shift.hit table x t=true := by
  have b := lateSound h
  unfold heard at h
  rw [same,Reader.atTick] at h
  have := h.1
  rw [Nat.add_sub_of_le (by omega : c≤t)] at b
  exact ⟨by omega,b⟩

theorem origin (a : Begins p) (h : Shift.hit table (sample p ((Queue.code p).row w)) t=true) :
    ∃e,valid p e ∧ wins p w e ∧ edge p e≤t := by
  rw [same,Reader.atTick,observed] at h
  obtain ⟨l,r⟩ := h
  obtain ⟨e,g,k,u⟩ := exact a r
  have b := room p e
  unfold finish at u
  exact ⟨e,g,k,by omega⟩

theorem lowerEpoch (h : edge p e≤c) : e≤epoch p c ∧ edge p (epoch p c)≤c := by
  obtain ⟨r,l⟩ := (within p (epoch p c) c).mp rfl
  have g : e≤epoch p c := by
    by_cases q : epoch p c<e
    · have := monotoneEdge (p:=p) (show epoch p c+1≤e by omega)
      omega
    omega
  refine ⟨g,?_⟩
  rcases r with r|r
  · exact Nat.le_trans (monotoneEdge (p:=p) (show epoch p c≤e by omega)) h
  exact r

theorem nextBeat (a : Begins p) (s : schedule p w z i)
    (h : Serial.base (panel p) z≤e) (l : edge p e≤c) :
    ∃k,c<pulse p z i k ∧ pulse p z i k≤5*ratio z*c ∧
      ∀r,r≤c → heard (sample p ((Queue.code p).row w)) r (pulse p z i k) := by
  obtain ⟨d,u⟩ := lowerEpoch l
  obtain ⟨k,q,j⟩ := nextSlot z s.1 (epoch p c)
  let f := revisit z i k
  have b : Serial.base (panel p) z≤f := by unfold f;omega
  have x := (within p (epoch p c) c).mp rfl
  have y : c<edge p f := Nat.lt_of_lt_of_le x.2 (monotoneEdge q)
  have m := period p f
  have n := spacious p f
  have v := Single.small p f
  have z' := monotoneEdge (p:=p) j
  rw [scaleEdge,Nat.mul_comm (edge p (epoch p c))] at z'
  have g : edge p f≤ratio z*c := Nat.le_trans z' (Nat.mul_le_mul_left _ u)
  have r : pulse p z i k≤5*edge p f := by
    change date p f+span p f+1≤_
    unfold span
    omega
  refine ⟨k,?_,?_,?_⟩
  · change _<date p f+span p f+1
    omega
  · rw [Nat.mul_assoc]
    exact Nat.le_trans r (Nat.mul_le_mul_left 5 g)
  intro r d'
  exact beat a s b (by change r+4≤date p f;omega)

theorem predictable (a : Begins p) (h : Shift.hit table (sample p ((Queue.code p).row w)) t=true) :
    ∃d,d*d≤2*t.log2 ∧ 5*65536^d≤t ∧
      ∀c,t≤c → ∃s,c<s ∧ s≤5*65536^d*c ∧
        ∀r,r≤c → heard (sample p ((Queue.code p).row w)) r s := by
  obtain ⟨e,g,v,l⟩ := origin a h
  obtain ⟨z,i,b,q⟩ := progression a g v
  have m := budget b l
  refine ⟨TrackFlag.Walk.stride z,m.2,m.1,?_⟩
  intro c k
  obtain ⟨n,u⟩ := nextBeat a q b (Nat.le_trans l k)
  exact ⟨_,u⟩

theorem quadratic (a : Begins p) (h : Shift.hit table (sample p ((Queue.code p).row w)) t=true)
    (c : Nat) :
    ∃s,max t c<s ∧ s≤t*max t c ∧ heard (sample p ((Queue.code p).row w)) c s := by
  obtain ⟨d,_,b,u⟩ := predictable a h
  obtain ⟨s,v,k,r⟩ := u _ (Nat.le_max_left t c)
  exact ⟨s,v,Nat.le_trans k (Nat.mul_le_mul_right _ b),r _ (Nat.le_max_right t c)⟩

end Rule30.TrackPairRead.Nine
