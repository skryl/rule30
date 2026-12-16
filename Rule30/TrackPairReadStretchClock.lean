import Rule30.TrackPairReadStretchData

/-! Decode a stretched clock without computing any oversized shift.
Positions outside the schedule see the genuinely blank exterior. -/
namespace Rule30.TrackPairRead.Stretch
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2000000

def tagged (t : Nat) := 3*2^(t.log2-1)
def decode (t : Nat) := t-tagged t
def valid (p : CTS.Program) (t : Nat) :=
  tagged t≤t ∧ bits p (decode t)=t.log2-1

instance (p : CTS.Program) (t : Nat) : Decidable (valid p t) := by unfold valid;infer_instance

def address (p : CTS.Program) (t : Nat) :=
  if valid p t then Short.address p (decode t) else Serial.nilRay p
def signal (p : CTS.Program) (x : Row) (t : Nat) :=
  (panel p).after x t (address p t)

theorem invert (p : CTS.Program) (u : Nat) : decode (time p u)=u := by
  rw [decode,tagged,length,Nat.add_sub_cancel,time,Nat.add_sub_cancel_left]

theorem encoded (p : CTS.Program) (u : Nat) : valid p (time p u) := by
  rw [valid,invert,tagged,length,Nat.add_sub_cancel,time]
  exact ⟨Nat.le_add_right ..,rfl⟩

theorem correct {p : CTS.Program} {t : Nat} (a : valid p t) : time p (decode t)=t := by
  rw [time,a.2]
  exact Nat.add_sub_of_le a.1

theorem mapped (p : CTS.Program) (x : Row) (u : Nat) :
    signal p x (time p u)=readAt p x u := by
  rw [signal,address,if_pos (encoded ..),invert,Short.addressCorrect]
  rfl

theorem high (p : CTS.Program) (w : Word) (t : Nat) :
    signal p ((Queue.code p).row w) t=true ↔
      ∃u,t=time p u ∧ readAt p ((Queue.code p).row w) u=true := by
  constructor
  · intro h
    by_cases a : valid p t
    · refine ⟨_,(correct a).symm,?_⟩
      rw [←mapped,correct a]
      exact h
    rw [signal,address,if_neg a,Serial.away] at h
    contradiction
  rintro ⟨u,rfl,h⟩
  exact (mapped ..).trans h

theorem alarm (p : CTS.Program) (w : Word) (t : Nat) :
    Serial.alarm (signal p ((Queue.code p).row w)) t ↔
      ∃u,t=time p u ∧ Serial.alarm (readAt p ((Queue.code p).row w)) u := by
  constructor
  · rintro ⟨a,b,s,d,e,f,g⟩
    obtain ⟨u,rfl,h⟩ := (high ..).mp b
    obtain ⟨v,rfl,i⟩ := (high ..).mp f
    rw [residue] at a e
    refine ⟨u,rfl,a,h,v,(order ..).mp d,e,i,?_⟩
    intro k r l
    rw [←mapped]
    exact g _ (strict p r) (strict p l)
  rintro ⟨u,rfl,a,b,v,d,e,f,g⟩
  refine ⟨(residue ..).trans a,(mapped ..).trans b,time p v,
    strict p d,(residue ..).trans e,(mapped ..).trans f,?_⟩
  intro s r l
  by_cases h : signal p ((Queue.code p).row w) s=true
  · obtain ⟨k,rfl,j⟩ := (high ..).mp h
    rw [g k ((order ..).mp r) ((order ..).mp l)] at j
    contradiction
  simpa using h

theorem reports (p : CTS.Program) (w : Word) (t : Nat) :
    Serial.fires (signal p ((Queue.code p).row w)) t=true ↔
      ∃u,t=time p u ∧ Serial.fires (Short.signal p ((Queue.code p).row w)) u=true := by
  simp only [Serial.report,alarm,unchanged]

end Rule30.TrackPairRead.Stretch
