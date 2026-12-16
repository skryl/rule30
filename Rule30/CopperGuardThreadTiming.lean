import Rule30.CopperGuardThreadMount

/-!
Each active launch precedes T strictly. T lies inside the actual
zero-pop interval. Each quiet launch occurs earlier still.
-/
namespace Rule30.Copper.GuardThread
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)

open GuardBatch (zeros rep copies plainJoin)
open Siren (plain packet Tape)

variable (s j : Nat) (h : j≤s)
include h

theorem launch : stamp s j false (rank s)+delta s j false=(rig s).D := by
  have g := absolute s j h false (rank s)
  rw [trainHead _ _ h] at g
  have e := ageShift s j h false
  change _=stopAge s at g
  omega

theorem offset : tick s j false (rank s)+(rig s).stride*delta s j false=T s := by
  change (rig s).stride*stamp s j false (rank s)+_=_
  rw [←Nat.mul_add,launch _ _ h,T,(rig s).date]

theorem pop : stamp s j false (rank s+1)=stamp s j false (rank s)+2^rank s*3 := by
  let k := rank s
  let w := true::true::false::Siren.render (buffer (s+1))
  have e : (current s j false k).tape=false::w := trainHead s j h
  have a := absolute s j h false k
  have q := absolute s j h false (k+1)
  rw [e] at a
  have f : (current s j false (k+1)).tape=w := by
    rw [current,successor]
    have v (x : CTS.Config program) (m : x.tape=false::w) : (CTS.next x).tape=w := by
      cases x with
      | mk _ y =>
        change y=false::w at m
        subst y;rfl
    exact v _ e
  rw [f] at q
  have d (k : Nat) (w : Word) : age k (false::w)+2^k*3=age (k+1) w := by
    rw [age,body,Bool.toNat_false,age,←Nat.mul_add,Nat.pow_succ,Nat.mul_assoc]
    congr 1;omega
  rw [←d,←a,Nat.add_assoc] at q
  exact Nat.add_left_cancel q

theorem during :
    tick s j false (rank s)<T s ∧
    T s<tick s j false (rank s)+(rig s).stride*2^rank s ∧
    T s<tick s j false (rank s+1) := by
  obtain ⟨a,b⟩ := window s j h false
  have u := Nat.mul_lt_mul_of_pos_left b (rig s).positive
  have p := Nat.mul_pos (rig s).positive a
  rw [←offset s j h]
  change _ ∧ _ ∧ _<(rig s).stride*stamp s j false (rank s+1)
  rw [pop _ _ h,Nat.mul_add,←Nat.mul_assoc]
  change _ ∧ _ ∧ _<tick s j false (rank s)+_
  omega

theorem quietEarlier : tick s j true (rank s)<tick s j false (rank s) := by
  have a := absolute s j h true (rank s)
  have q := absolute s j h false (rank s)
  rw [quietHead _ _ h] at a
  rw [trainHead _ _ h,changed] at q
  let u := Siren.render (buffer (s+1))
  change age 0 _+_=age (rank s) u at a
  have n : body u<body (train s) := GuardBatch.longer _ _ (by
    rw [train,List.length_append,show Siren.flag.length=4 from rfl];unfold u;omega)
  have g : age (rank s) u+2^rank s≤age (rank s) (train s) := by
    rw [age,age,←Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  have d : 2^line j<2^rank s := by
    have a : line j+1≤rank s := by have := bound s j false h;unfold order at *;omega
    have g := Nat.pow_le_pow_right (by decide : 0<2) a
    rw [Nat.pow_succ] at g
    have := Nat.two_pow_pos (line j);omega
  change (rig s).stride*stamp s j true (rank s)<(rig s).stride*stamp s j false (rank s)
  exact Nat.mul_lt_mul_of_pos_left (by omega) (rig s).positive

end Rule30.Copper.GuardThread
