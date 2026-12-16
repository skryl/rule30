import Rule30.TrackPairReadStretchSize

/-! Each new observation is made on the very same evolving row.
Changing the clock preserves the decisive prefix of every proposal. -/
namespace Rule30.TrackPairRead.Stretch
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
open Serial (slot label base offset live proposal)
open Short (day beginAt pad)
set_option Elab.async false
set_option maxHeartbeats 2000000

def readAt (p : CTS.Program) (x : Row) (u : Nat) :=
  (panel p).after x (time p u) (Short.ray p u)

def shots (p : CTS.Program) (z : Word) (i : Nat) (a : Bool) :=
  time p (day p z i a)
def photo (p : CTS.Program) (x : Row) (z : Word) :=
  Short.query p x z (shots p z)

theorem large (p : CTS.Program) (z : Word) (i : Nat) (a : Bool) :
    4*z.length≤(day p z i a).log2 := by
  have g : 0<(if a then 8 else 4)-Serial.date p z a%3 := by split <;> omega
  have h := Nat.le_mul_of_pos_right (pad z.length) g
  have t : 2^(4*z.length)≤day p z i a := by
    unfold day Short.appointed
    unfold pad at *
    omega
  exact (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) t))).mpr t

theorem legal (p : CTS.Program) (z : Word) : Short.legal p z (shots p z) := by
  intro i a
  have l : Short.later z ∣ 2^(bits p (day p z i a)) := by
    have h := large p z i a
    have d := Serial.short z
    unfold Short.later Short.level bits
    exact Nat.pow_dvd_pow 2 (by omega)
  obtain ⟨v,k⟩ := l
  obtain ⟨c,f⟩ := Short.shift p z i a
  refine ⟨c+3*v,?_⟩
  rw [shots,time,k,f,Nat.mul_add]
  ac_rfl

variable {p : CTS.Program} {z : Word} {i : Nat}

theorem marker (p : CTS.Program) (w z : Word) :
    readAt p ((Queue.code p).row w) (beginAt p z)=true := by
  have e : label (panel p) (base (panel p) z)=z := Serial.valid (Serial.room (panel p) z).1
  simp only [readAt,Short.ray,Short.startCode,e,Short.select,if_true,Queue.encoded,
    Queue.install,Queue.Panel.deck,(panel p).clock]
  exact (((panel p).blank 0 _).mp (((panel p).reset _ 0).mpr (by simp))).1

theorem sample (w : Word) (l : live p z i) (a : Bool) :
    readAt p ((Queue.code p).row w) (day p z i a)=
    photo p ((Queue.code p).row w) z i a := by
  have n := Nat.ne_of_gt (Short.afterStart l a)
  have e : Short.ray p (day p z i a)=offset (panel p) i := by
    simp only [Short.ray,Short.dayCode l,Serial.valid l.1]
    rw [slot,Nat.add_sub_cancel_left,Short.select,if_neg n,if_pos]
    exact ⟨l.1,l.2,by cases a <;> simp⟩
  rw [readAt,e]
  rfl

theorem frame (p : CTS.Program) (w : Word) :
    Short.Frame p (readAt p ((Queue.code p).row w)) (photo p ((Queue.code p).row w)) := by
  refine ⟨marker p w,fun l => sample w l,?_⟩
  intro t h
  have g := h
  let z := label (panel p) (Short.epoch (panel p) t)
  let i := Short.epoch (panel p) t-base (panel p) z
  change (panel p).after _ (time p t) (Short.select p t z i)=true at g
  unfold Short.select at g
  split at g
  · exact .inl ⟨z,by assumption⟩
  split at g
  · rename_i k
    obtain ⟨x,y,u|u⟩ := k
    · rw [u] at h
      exact .inr ⟨_,_,false,⟨x,y⟩,u,(sample w ⟨x,y⟩ false).symm.trans h⟩
    · rw [u] at h
      exact .inr ⟨_,_,true,⟨x,y⟩,u,(sample w ⟨x,y⟩ true).symm.trans h⟩
  rw [Serial.away] at g
  contradiction

theorem unchanged (p : CTS.Program) (w : Word) (u : Nat) :
    Serial.alarm (readAt p ((Queue.code p).row w)) u ↔
    Serial.alarm (Short.signal p ((Queue.code p).row w)) u := by
  have e (v : Word) (j : Nat) :
      (live p v j ∧ Short.good (photo p ((Queue.code p).row w) v) j) ↔
        Short.wins p ((Queue.code p).row w) v j := by
    rw [photo,Short.retime p w v _ (legal p v),Short.winsIff]
    rfl
  constructor
  · intro h
    obtain ⟨v,j,b,rfl⟩ := (frame p w).recover h
    exact Short.process ((e v j).mp b)
  intro h
  obtain ⟨v,j,b,rfl⟩ := Short.recover h
  exact (frame p w).process ((e v j).mpr b)

end Rule30.TrackPairRead.Stretch
