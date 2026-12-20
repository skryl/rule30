import Rule30.GridRevisitMajorityLookupPopulation

/-!
Absolute geometry and independent inputs of the fixed-site population lookup. Its only live input sites are the address bits and the two table columns.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Visit Visit.Quad.Pulse.Beat.Toggle.Meet.Lane Echo
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

open Twin.Stage
open Field.Pair.Trio
open Field.Pair.Trio.Logic
set_option exponentiation.threshold 2048

namespace Signed

variable {x s : Tape} {w : Tape → Tape} {n i j k : Nat} {b neg a : Bool}

namespace Lookup
variable {p v : List Op} {u : Input} {m c : Nat}
variable {d e : Input}

namespace Station

namespace Population

def votePin (n j : Nat) : Int := -26+2106*↑n-6642*↑j
def firstPin (n j : Nat) : Int := -26-4536*↑n-984*↑j
def secondPin (n j : Nat) : Int := -306-4536*↑n-984*↑j

theorem outside (n : Nat) (u d e : Input) (i : Int)
    (h : i< -939-5520*↑n ∨ 117+2106*↑n<i) : shown n u d e i=false := by
  rw [shown,board,HiddenTile.Fir.view,row]
  apply Script.outside
  unfold Script.date Script.center origin
  rw [(sizes _ _).1,length]
  omega

private theorem code_slot (h : j<n) : (code n)[27*j]'(by rw [length];omega)=set := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [code]
    rw [List.getElem_append_left (by rw [List.length_append,length,List.length_singleton];omega)]
    by_cases g : j<n
    · rw [List.getElem_append_left (by rw [length];omega)]
      exact ih g
    have q : j=n := by omega
    subst j
    rw [List.getElem_append_right (by rw [length];omega)]
    simp [length]

private theorem locate (n j : Nat) (h : j<n) :
    origin (n+1)+votePin n j=
       atPin (code n) (n+1) (27*j) (by rw [(sizes _ _).1,length];omega) := by
  rw [atPin,Script.pin]
  simp only
  simp only [start]
  rw [List.getElem_append_left (by rw [length];omega),code_slot h]
  rw [show set.pin=71 by rfl]
  have z := (sizes (code n) (n+1)).1
  unfold start at z
  unfold origin votePin Script.center
  rw [z,length]
  omega

private theorem position (n j : Nat) (h : j<n+1) (b : Bool) :
    origin (n+1)+(if b then secondPin n j else firstPin n j)=dataPin (code n) (n+1) j b h := by
  obtain ⟨v,z,_,_⟩ := tails (code n) h
  have e : start (code n) (n+1)=start (code n) j++(record++v) := by simpa [fetch,record] using z
  have y : (start (code n) (n+1))[(code n).length+4*j+b.toNat]'(by
      rw [(sizes _ _).1]; cases b <;> simp <;> omega)=if b then join else set := by
    simp only [e]
    rw [List.getElem_append_right (by rw [(sizes _ _).1];omega)]
    simp only [(sizes (code n) j).1, Nat.add_sub_cancel_left]
    cases b <;> rfl
  rw [dataPin,atPin,Script.pin]
  simp only
  rw [y]
  unfold origin secondPin firstPin Script.center
  rw [(sizes _ _).1,length]
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true,Bool.toNat_true,Bool.toNat_false,
    show join.pin=105 by rfl,show set.pin=71 by rfl] <;> omega

theorem vote (u d e : Input) (h : j<n) : shown n u d e (votePin n j)=u j := by
  rw [shown,board,HiddenTile.Fir.view,locate n j h,initial _ _ _ _ _ (by rw [length];omega)]
  simp [votes]

theorem data (u d e : Input) (h : j<n+1) :
    shown n u d e (firstPin n j)=d j ∧ shown n u d e (secondPin n j)=e j := by
  have t := position n j h false
  have q := position n j h true
  simp only [Bool.false_eq_true,if_false,if_true] at t q
  rw [shown,board,HiddenTile.Fir.view,HiddenTile.Fir.view,t,q,tablePin,tablePin]
  exact ⟨rfl,rfl⟩

theorem fixed (n : Nat) (u v d e f g : Input) (i : Int)
    (a : ∀j<n,i≠votePin n j) (b : ∀j<n+1,i≠firstPin n j)
    (c : ∀j<n+1,i≠secondPin n j) :
    shown n u d e i=shown n v f g i := by
  let p:=start (code n) (n+1)
  rw [shown,shown,board,board,HiddenTile.Fir.view,HiddenTile.Fir.view,row,row]
  by_cases h : ∃j,origin (n+1)+i=Script.pin p j
  · obtain ⟨j,l⟩ := h
    have len : p.length=27*n+4*(n+1) := (sizes _ _).1.trans (by rw [length])
    have size := length n
    have r := j.isLt
    rw [l,Script.valueAt,Script.valueAt,input,input,length]
    split
    · rw [votes,votes]
      split
      · have q := locate n (j.val/27) (by omega)
        apply False.elim
        apply a (j.val/27) (by omega)
        have z : j=⟨27*(j.val/27),by omega⟩ :=
          Fin.ext (by simp only;omega)
        rw [z] at l
        exact Int.add_left_cancel (l.trans q.symm)
      rfl
    split
    · have q := position n ((j.val-27*n)/4) (by omega) false
      apply False.elim
      apply b ((j.val-27*n)/4) (by omega)
      have z : j=⟨(code n).length+4*((j.val-27*n)/4)+false.toNat,by
          simp only [Bool.toNat_true,Bool.toNat_false];omega⟩ :=
        Fin.ext (by simp only [length,Bool.toNat_false];omega)
      rw [z] at l
      exact Int.add_left_cancel (l.trans q.symm)
    split
    · have q := position n ((j.val-27*n)/4) (by omega) true
      apply False.elim
      apply c ((j.val-27*n)/4) (by omega)
      have z : j=⟨(code n).length+4*((j.val-27*n)/4)+true.toNat,by
          simp only [Bool.toNat_true,Bool.toNat_false];omega⟩ :=
        Fin.ext (by simp only [length,Bool.toNat_true];omega)
      rw [z] at l
      exact Int.add_left_cancel (l.trans q.symm)
    rfl
  exact Script.common _ _ _ _ (fun j e=> h ⟨j,e⟩)

end Population
end Station
end Lookup
end Signed

end Rule30.Grid.Revisit.Majority
