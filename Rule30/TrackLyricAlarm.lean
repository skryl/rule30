import Rule30.TrackLyricController

namespace Rule30.TrackLyric
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.B75
open Meter (Schedule good)
open TrackDuet (Film Dates blockTime Ongoing)
set_option Elab.async false
set_option maxHeartbeats 550000
open TrackAria (S ratio rank period beginAt)
open TrackDuet (Book boot issue Matches Tail)
open ForwardLoom.Spur (heads)

open TrackDuet (edge tape Stop)
open TrackAria (Fixed Loaded)

def sender (P : CTS.Program) (x : Row) (n : Nat) (η : Lane) :=
  let u := tape x n
  wire P u η (ages P u x (edge n) η)

def screen (P : CTS.Program) (x : Row) (n : Nat) (η : Lane) :=
  movie x (sender P x n η)

def showAfter (P : CTS.Program) (x : Row) (η : Lane) (t : Nat) :=
  ∃n,Stop x n ∧ ∃s,t≤s ∧ Strike.alarm.fires (screen P x n η s)

variable {x : Row} {P : CTS.Program} {u : Word} {η : Lane}
    (q : Ongoing P u) (r : Loaded x u) (w : Drop P u η)

include q r w in
theorem sends : sender P x u.length η=route P u η := by
  unfold sender
  rw [r.2.2.1]
  simp only [dates q r.1 r.2.1 w,route]

include q r w in
theorem physical (t : Nat) :
    Strike.alarm.fires (screen P x u.length η t) ↔
      ∃i,(Early (route P u η) (cursor (route P u η) i).1 ∧
        (cursor (route P u η) i).2<2) ∧ t=train (route P u η) (i+1)+978 := by
  rw [screen,sends q r w,allTicks (proper q w) r.1]

include q r w in
theorem singlePin (t : Nat) (a : receive (sender P x u.length η) t=true) :
    let y := screen P x u.length η t
    y (-8)=false ∧ Strike.pin y true (-8)=true ∧
      ∀j,j≠ -8 → Strike.pin y true j=y j := by
  rw [sends q r w] at a
  rw [screen,sends q r w]
  exact single (proper q w) r.1 a

include q r w in
theorem sound (t : Nat) (a : showAfter P x η t) :
    ∃k d,η k=some d ∧ (line P u k).length≤10 := by
  obtain ⟨n,h,s,_,g⟩ := a
  rw [h.unique r.2.2.2] at g
  obtain ⟨i,⟨f,_⟩,_⟩ := (physical q r w _).mp g
  obtain ⟨k,d,_,b,c⟩ := (eligible w _).mp f
  exact ⟨k,d,b,c⟩

include q r w in
theorem positiveAfter (t : Nat) {k d : Nat} (a : t≤k)
    (y : η k=some d) (f : (line P u k).length≤10) : showAfter P x η t := by
  let L := route P u η
  have l : Early L (slot P u k) := (eligible w _).mpr ⟨_,_,rfl,y,f⟩
  obtain ⟨i,h⟩ := visit L (slot P u k)
  have s := (legal L i).1
  rw [h] at s
  have n : k≤i := Nat.le_trans (Nat.le_add_left k _) s
  have e := Strike.floorDate (schedule (proper q w)) (i+1)
  unfold Strike.date at e
  refine ⟨_,r.2.2.2,train (route P u η) (i+1)+978,by omega,
    (physical q r w _).mpr ⟨i,?_,rfl⟩⟩
  unfold L at h l
  rw [h]
  exact ⟨l,show 0<2 by decide⟩

end Rule30.TrackLyric
