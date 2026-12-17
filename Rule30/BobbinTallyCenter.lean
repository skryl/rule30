import Rule30.BobbinTallyVote

/-! A phase-two observation displaced by an unknown number m of X
writes. At relative address k the head is high precisely when
m equals k. Both signs of the displacement are allowed. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Tally
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase scan children)
open Weft (Maps Port)
set_option Elab.async false


def center (r : Nat) := copies Y r++(Z++guard)

theorem middle (r : Nat) :
    slot 1 (3*r+1)=center r ∧ slot 0 (3*r+2)=center r := by
  rw [slot,slot,show (3*r+1)/3=r by omega,show (3*r+2)/3=r by omega,
    show clock (3*r+1)=1 from Fin.ext (show (3*r+1)%3=1 by omega),
    show clock (3*r+2)=2 from Fin.ext (show (3*r+2)%3=2 by omega)]
  exact ⟨rfl,rfl⟩

theorem centerLength (r : Nat) : (center r).length=5*(r+3) := by
  rw [←(middle r).1,slotWidth,show (1:Digit).val=1 from rfl]
  omega

theorem blankHead {n i : Nat} (h : i<n) (u : Word) :
    (copies Y n++u)[5*i+3]?=some false := by
  have q : copies Y n=copies Y i++(Y++copies Y (n-i-1)) := by
    rw [←show copies Y (n-i-1+1)=Y++copies Y (n-i-1) from rfl,←blanks,show i+(n-i-1+1)=n by omega]
  rw [q,List.append_assoc,List.getElem?_append_right (by
    rw [copies.length,show Y.length=5 from rfl];omega),copies.length,
    show Y.length=5 from rfl,Nat.add_sub_cancel_left]
  rfl

variable {u : Word} {r m k b : Nat}

theorem locate (h : u.length=5*(b+m)) (l : m≤r) (j : k≤r) (w : Word) :
    (u++(center r++(copies Y r++w)))[5*(b+r+k)+3]?=some (decide (m=k)) := by
  rw [List.getElem?_append_right (by omega),h,center,List.append_assoc]
  by_cases z : k<m
  · rw [show 5*(b+r+k)+3-5*(b+m)=5*(r+k-m)+3 by omega,blankHead (by omega),
      decide_eq_false (by omega : m≠k)]
  rw [List.getElem?_append_right (by
    rw [copies.length,show Y.length=5 from rfl];omega),copies.length,show Y.length=5 from rfl]
  by_cases e : m=k
  · rw [show 5*(b+r+k)+3-5*(b+m)-5*r=3 by omega,e]
    simp [Z]
  have q : guard++copies Y r=copies Y (2+r) := (blanks 2 r).symm
  rw [List.append_assoc Z,List.getElem?_append_right (by rw [show Z.length=5 from rfl];omega),
    show Z.length=5 from rfl,←List.append_assoc,q,
    show 5*(b+r+k)+3-5*(b+m)-5*r-5=5*(k-m-1)+3 by omega,blankHead (by omega),decide_eq_false e]

def row (r n : Nat) := copies (center r) n

theorem locateAll {v : Index} {i : Nat} (h : u.length=5*(offset r i+m))
    (l : m≤r) (t : near r v) (w : Word) :
    marked (u++(row r v.length++(copies Y r++w))) (sites r i v) (votes m v) := by
  induction v generalizing i u with
  | nil => trivial
  | cons k v ih =>
    have g := t k (by simp)
    have d : (u++center r).length=5*(offset r (i+1)+m) := by
      rw [List.length_append,h,centerLength,offsetNext]
      omega
    change _ ∧ _
    constructor
    · have e : ∃z,row r v.length++(copies Y r++w)=copies Y r++z := by
        cases v.length with
        | zero => exact ⟨_,rfl⟩
        | succ n =>
          change ∃z,(center r++row r n)++_=_
          rw [center,List.append_assoc,List.append_assoc]
          exact ⟨_,rfl⟩
      obtain ⟨z,e⟩ := e
      change (u++((center r++row r v.length)++_))[loc r i k]?=_
      rw [List.append_assoc (center r),e]
      exact locate h l g _
    change marked (u++((center r++row r v.length)++_)) _ _
    rw [List.append_assoc (center r),←List.append_assoc u]
    exact ih d (fun k m => t k (List.mem_cons_of_mem _ m))


end Rule30.ForwardLoom.Bobbin.Trit.Tally
