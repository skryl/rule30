import Rule30.HiddenTileHollyBridgeFixed

/-! The same two-way loss from one raw flip with common backgrounds.
All unedited and edited clocks are compared for every tick through
the last missing high and across the infinite terminal release. -/
namespace Rule30.HiddenTile.Holly.Home.Bridge.Fixed
open Ivy.Fifo (Word)
open Serial (segment)
open Alder (change)
open Fir (view)

def start (j : Nat) := date j+1
def remaining (ds : Word) (j r : Nat) := n ds r-start j
def changedRow (ds : Word) (j r : Nat) := changed (board true true ds r) j
def active (ds : Word) (j r : Nat) := changedRow ds j r (backTime j)
def activeInput (ds : Word) (j : Nat) := reg (digit ds j) (!(digit ds j)) ds (start j)

variable {ds : Word} {j r k t : Nat} {i : Int}

theorem enough (l : j<ds.length) (r : Nat) :
    n ds r=start j+remaining ds j r := by
  have a : start j<n ds r := by unfold n drain start date;omega
  unfold remaining
  omega

theorem original (l : j<ds.length) (r : Nat) :
    let ks := segment (feed ds) (start j) (remaining ds j r)
    Packet (orbit (run (board true true ds r) 156) (date j))
      (turn (hold (digit ds j)) (Serial.tape ks)) (packedPair true true) := by
  have v := (ready true true ds r).after
  have p : n ds r=date j+(remaining ds j r+1) := by
    have := enough l r
    unfold start at *
    omega
  generalize board true true ds r=x at *
  rw [p,segment.join] at v
  have q := v.split
  rw [segment.length,segment.eval,Nat.zero_add,segment,Serial.Loaded,Serial.tape,(high l).1] at q
  rw [←stored true true l]
  exact q

theorem crossing (l : j<ds.length) (r : Nat) {ks : Code} (h : Split (digit ds j) ks) :
    Held (view (bus (board true true ds r) j) 2370)
      (load (0::ks) (Serial.tape (segment (feed ds) (start j) (remaining ds j r)))) (old (digit ds j)) := by
  rw [bus,editTime,run_add,run_add _ 156]
  exact h.atCut (original l r)

theorem pin (l : j<ds.length) (r : Nat) :
    run (board true true ds r) (editTime j) 2375=digit ds j := by
  obtain ⟨_,h⟩ := decomposition (digit ds j)
  have q := bit (crossing l r h)
  rwa [view,bus,show (2370:Int)+5=2375 by decide] at q

theorem shadow (l : j<ds.length) (v : t≤backTime j) (a : i< -65) :
    changedRow ds j r t i=run (board true true ds r) t i := by
  by_cases q : t<editTime j
  · rw [changedRow,changed,change,if_pos q]
  obtain ⟨_,h⟩ := decomposition (digit ds j)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show editTime j≤t by omega)
  rw [travel] at v
  rw [changedRow,changed,change,if_neg (by omega),Nat.add_sub_cancel_left,run_add]
  exact h.shadow (crossing l r h) (by omega) a

theorem restart (l : j<ds.length) (r : Nat) :
    Serial.Loaded (active ds j r) (segment (feed ds) (start j) (remaining ds j r)) (activeInput ds j) := by
  obtain ⟨_,h⟩ := decomposition (digit ds j)
  rw [active,changedRow,changed,change,travel,if_neg (by omega),Nat.add_sub_cancel_left,
    activeInput,start,(cross _ _ l (stored _ _ l)).1]
  exact h.alternate (crossing l r h)

theorem stateAt (ds : Word) (j k : Nat) :
    state (feed ds) (start j) (activeInput ds j) k=
      reg (digit ds j) (!(digit ds j)) ds (start j+k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [state,ih,←Nat.add_assoc,nextStep]

theorem read (ds : Word) (j : Nat) (h : k≤remaining ds j r) :
    Serial.value (segment (feed ds) (start j) (remaining ds j r)) (activeInput ds j) k=4 ↔
      launchDate ds j≤start j+k := by
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le h
  rw [Serial.value,e,segment.join]
  have q := @List.take_left Map (segment (feed ds) (start j) k)
    (segment (feed ds) (start j+k) m)
  rw [segment.length] at q
  rw [q,segment.eval,stateAt,marked,alteredTape]
  rfl

theorem emptyAt (l : j<ds.length) (r : Nat) (t : Nat) :
    detector.fires (changedRow ds j r t) ↔
      ∃k,launchDate ds j≤k ∧ k≤n ds r ∧ t=Direct.date k := by
  have f := future l
  by_cases h : t<backTime j
  · constructor
    · intro v
      have u : detector.fires (run (board true true ds r) t) := by
        rw [fires] at v ⊢
        intro i a b
        rw [←shadow l (by omega : t≤backTime j) (by omega : -790+i< -65)]
        exact v i a b
      obtain ⟨k,_,_,q⟩ := (spatial _ _ _ _ _).mp u
      exact False.elim (((sourceOutcome true true ds).mp ⟨k,q⟩) ⟨rfl,rfl⟩)
    rintro ⟨k,u,_,rfl⟩
    unfold Direct.date anchor backTime period at h
    omega
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show backTime j≤t by omega)
  have v := (restart l r).spatial u
  rw [segment.length] at v
  rw [changedRow,changed.later,←show active ds j r=changed _ _ _ by rfl,v]
  have z := enough l r
  constructor
  · rintro ⟨k,a,rfl,b⟩
    exact ⟨_,(read _ _ a).mp b,by omega,by unfold start backTime Direct.date anchor period;omega⟩
  rintro ⟨k,p,q,e⟩
  have a : start j≤k := by unfold start;omega
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le a
  have b : s≤remaining ds j r := by omega
  exact ⟨s,b,by unfold start backTime Direct.date anchor period at *;omega,(read _ _ b).mpr p⟩

end Rule30.HiddenTile.Holly.Home.Bridge.Fixed
