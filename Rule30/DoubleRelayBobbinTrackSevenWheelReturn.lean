import Rule30.DoubleRelayBobbinTrackSevenWheelReplay
import Rule30.DoubleRelayBobbinTrackSevenWheelThin
import Rule30.DoubleRelayBobbinTrackLatchDuoEastFlex

/-! Return from arbitrarily many authentic command copies. Even
different commands may share one representative in the same run.
No extra highs are admitted in the physical transmission contract. -/
namespace Rule30.TrackChime.Seven.Wheel
open TagRelay TagRelay.Apex
open ForwardLoom.B75.Diagonal (data enable agrees)
open Trio (State)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 1500000

open DoubleRelay.Bobbin.Track.Latch
open DoubleRelay.Bobbin.Track.Latch.Duo
open HiddenTile.Ivy.Fifo (Word)


abbrev Mask := Nat → Nat → Prop

structure Safe (w : Mask) : Prop where
  positive : ∀{i k},w i k → 0<k
  span : ∀{i j r s},i<j → w i r → w j s → r≤2*s

def arrive (P v : Word) (c i k : Nat) :=
  2097151+East.date P v i k+round*(c*(East.site P v i k).toNat)

def genuine (P v : Word) (i k : Nat) :=
  run (East.row P v) (East.date P v i k) (East.site P v i k)=true

def heard (P v : Word) (w : Mask) (c t : Nat) :=
  ∃i k,w i k ∧ genuine P v i k ∧ arrive P v c i k=t

def kept (P v : Word) (w : Mask) (t : Nat) :=
  ∃i,Duo.samples P v true i=true ∧ East.tick P v i=t ∧ ∃k,w i k

def represents (P v : Word) (w : Mask) (c a b : Nat) :=
  ∃i k,w i k ∧ genuine P v i k ∧ East.tick P v i=a ∧ arrive P v c i k=b

variable {P v : Word} {H : Prop} {c i j r s : Nat} {w : Mask} {x : Row}

theorem origin (P v : Word) (t : Nat) :
    Duo.pulses P v true 0 t ↔ ∃i,Duo.samples P v true i=true ∧ East.tick P v i=t := by
  simp only [Duo.pulses,Duo.arrival,East.tick,Nat.zero_add,↓reduceIte]

theorem subset (P v : Word) (w : Mask) (t : Nat) :
    kept P v w t → Duo.pulses P v true 0 t := by
  rintro ⟨i,y,e,_⟩
  exact (origin ..).mpr ⟨_,y,e⟩

theorem labeled (P v : Word) (c i k : Nat) :
    arrive P v c i k%7=East.tick P v i%7 := by
  have := East.mod7 P v i k
  unfold arrive round
  omega

theorem whole (t : Duo.Tuned P) (v : Word) (w : Mask) (c : Nat) :
    Gridded (heard P v w c) := by
  rintro _ ⟨i,k,_,_,rfl⟩
  have := East.lattice t v i k
  unfold arrive round
  omega

theorem strictly {i j k l : Nat} (P v : Word) (c : Nat)
    (d : East.date P v i k<East.date P v j l)
    (g : East.site P v i k<East.site P v j l) :
    arrive P v c i k<arrive P v c j l := by
  have z := Nat.mul_le_mul_left c
    (show (East.site P v i k).toNat≤(East.site P v j l).toNat by omega)
  unfold arrive round
  omega

theorem across (h : Emitter P v H) (u : Safe w) (a : i<j) (e : w i r) (f : w j s) :
    arrive P v c i r<arrive P v c j s := by
  obtain ⟨x,y⟩ := East.moving h a (u.positive e) (u.span a e f)
  exact strictly P v c y x

theorem inside (P v : Word) (c i : Nat) (a : r<s) :
    arrive P v c i r<arrive P v c i s := by
  obtain ⟨x,y⟩ := East.within P v i a
  exact strictly P v c y x

theorem copies (h : Emitter P v H) (u : Safe w) (c : Nat) :
    Runs 4 0 (kept P v w) (heard P v w c) (represents P v w c) := by
  constructor
  · rintro _ ⟨i,y,rfl,k,z⟩
    exact ⟨_,i,k,z,(East.copy P v i k).trans y,rfl,rfl⟩
  · rintro _ ⟨i,k,z,y,rfl⟩
    exact ⟨_,i,k,z,y,rfl,rfl⟩
  · rintro _ _ ⟨i,k,z,y,rfl,rfl⟩
    have m := (East.copy P v i k).symm.trans y
    exact ⟨⟨i,m,rfl,k,z⟩,⟨i,k,z,y,rfl⟩,by rw [labeled],by rw [labeled]⟩
  rintro _ _ _ _ ⟨i,r,z,_,rfl,rfl⟩ ⟨j,s,y,_,rfl,rfl⟩ l
  have p : i<j := by
    rcases Nat.lt_trichotomy i j with m|rfl|m
    · exact m
    · omega
    have := East.rising h m
    omega
  exact Nat.le_of_lt (across h u p z y)

theorem observed (t : Duo.Tuned P) (h : Emitter P v H) (safe : ¬H → Edge.Last P v)
    (u : Safe w) (k : cover 4 0 (Duo.pulses P v true 0) (kept P v w))
    (a : Armed (receiver true) x)
    (e : Supplies x (heard P v w c)) (dense : Bool) :
    ((∃j,test count dense x j) ↔ H) ∧
    ((∃j,∀m,j≤m → test count dense x (1048576*m+15679)) ↔ H) := by
  have z := runAlarm a (by decide) (copies h u c) (whole t v w c) e dense
  have f : pairHits 4 0 (Duo.pulses P v true 0) ↔ H := criterion t h safe true
  simp only [Duo.left,Duo.right,↓reduceIte] at z
  rwa [exactSubset (subset P v w) k (by decide),f] at z

end Rule30.TrackChime.Seven.Wheel
