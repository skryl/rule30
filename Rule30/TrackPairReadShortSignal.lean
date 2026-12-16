import Rule30.TrackPairReadShortDates

/-! The shorter address path. Every high is a true start marker or a
read at one precisely specified probe date. The answers beyond the
winning prefix need not agree with the original photographs. -/
namespace Rule30.TrackPairRead.Short
open Rotor.Front.Pair.Compass
open Queue (Panel panel)
open Pulse (Word)
open Serial (slot capacity base label offset nilRay ready live proposal)
set_option Elab.async false
set_option maxHeartbeats 1900000

def select (p : CTS.Program) (t : Nat) (z : Word) (i : Nat) : Int :=
  if t=beginAt p z then (panel p).source
  else if i<capacity (panel p) z ∧ ready p z ∧
    (t=day p z i false ∨ t=day p z i true) then offset (panel p) i
  else nilRay p

def ray (p : CTS.Program) (t : Nat) : Int :=
  let q := panel p
  let e := epoch q t
  let z := label q e
  select p t z (e-base q z)

def signal (p : CTS.Program) (x : Row) (t : Nat) :=
  (panel p).after x t (ray p t)
def value (p : CTS.Program) (x : Row) (z : Word) :=
  query p x z (day p z)

def wins (p : CTS.Program) (x : Row) (z : Word) (i : Nat) :=
  live p z i ∧ good (value p x z) i

variable {p : CTS.Program} {z : Word} {i t : Nat}

theorem winsIff (p : CTS.Program) (w z : Word) (i : Nat) :
    wins p ((Queue.code p).row w) z i ↔ Serial.wins p ((Queue.code p).row w) z i := by
  rw [wins,value,retime p w z _ (shift p z)]
  rfl

theorem succeeds (p : CTS.Program) (w z : Word) :
    trial p ((Queue.code p).row w) (proposal z) ↔
      ∃i,wins p ((Queue.code p).row w) z i := by
  simp only [winsIff,Serial.succeeds]

theorem marker (p : CTS.Program) (w z : Word) :
    signal p ((Queue.code p).row w) (beginAt p z)=true := by
  have e : label (panel p) (base (panel p) z)=z := Serial.valid (Serial.room (panel p) z).1
  simp only [signal,ray,startCode,e,select,if_true,Queue.encoded,Queue.install,Queue.Panel.deck,
    (panel p).clock]
  exact (((panel p).blank 0 _).mp (((panel p).reset _ 0).mpr (by simp))).1

theorem sample (w : Word) (l : live p z i) (a : Bool) :
    signal p ((Queue.code p).row w) (day p z i a)=
    value p ((Queue.code p).row w) z i a := by
  have n := Nat.ne_of_gt (afterStart l a)
  have e : ray p (day p z i a)=offset (panel p) i := by
    simp only [ray,dayCode l,Serial.valid l.1]
    rw [slot,Nat.add_sub_cancel_left,select,if_neg n,if_pos]
    exact ⟨l.1,l.2,by cases a <;> simp⟩
  rw [signal,e]
  rfl

theorem high (p : CTS.Program) (w : Word) (t : Nat) :
    signal p ((Queue.code p).row w) t=true ↔
    (∃z,t=beginAt p z) ∨
    (∃z i a,live p z i ∧ t=day p z i a ∧ value p ((Queue.code p).row w) z i a=true) := by
  constructor
  · intro h
    have g := h
    let z := label (panel p) (epoch (panel p) t)
    let i := epoch (panel p) t-base (panel p) z
    change (panel p).after _ t (select p t z i)=true at g
    unfold select at g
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
  rintro (⟨z,rfl⟩|⟨z,i,a,l,rfl,h⟩)
  · exact marker p w z
  exact (sample w l a).trans h

end Rule30.TrackPairRead.Short
