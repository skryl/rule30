import Rule30.DoubleRelayBobbinTrackPostFlashBankCode

/-! The first input bit lives in one cell, independently of the
remaining word. At every width of two or more, even a finite parity
of initial cells cannot equal the alarm verdict on all inputs. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Bank
open Rotor.Front.Pair.Compass.Queue.Flare
set_option Elab.async false

theorem replaceFirst (v : Bits) (b c : Bool) (j : Int) :
    row (c::v) j=if j=east (v.length+1)-1 then c else row (b::v) j := by
  have s := switch [] v b c
  simp only [List.nil_append,List.length_nil,atRank,Penta.Splice.base] at s
  rw [row,row,Beam.east,Beam.east,←s,withBit,List.length_cons,List.length_cons]
  simp only [show j-east (v.length+1)= -1 ↔ j=east (v.length+1)-1 by omega]

theorem literal (v : Bits) (b : Bool) : row (b::v) (east (v.length+1)-1)=b := by
  rw [replaceFirst v false,if_pos rfl]

def parity : List Int → Row → Bool
  | [],_ => false
  | j::js,x => xor (x j) (parity js x)

private theorem equal (v w : Bits) (h : v.length=w.length) (j : Int) :
    xor (row (false::v) j) (row (true::v) j)=xor (row (false::w) j) (row (true::w) j) := by
  rw [replaceFirst v false true j,replaceFirst w false true j,h]
  split
  next e =>
    rw [e,literal,←h,literal]
  simp only [Bool.xor_self]

private theorem diff (x y z w : Row) (e : ∀j, xor (x j) (y j)=xor (z j) (w j)) (js : List Int) :
    xor (parity js x) (parity js y)=xor (parity js z) (parity js w) := by
  have c : ∀a b c d : Bool,xor (xor a b) (xor c d)=xor (xor a c) (xor b d) := by decide
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [parity]
    rw [c,c (z j) _ (w j),e,ih]

private theorem conflict (q a b c d : Bool) (e : xor a b=xor c d)
    (r : xor q a=true ↔ True) (s : xor q b=true ↔ False)
    (t : xor q c=true ↔ False) (u : xor q d=true ↔ False) : False := by
  revert e r s t u
  cases q <;> cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem separate (n : Nat) (js : List Int) (q : Bool) :
    ¬∀v : Bits,v.length=n+2 → (xor q (parity js (row v))=true ↔ Column.detects (row v)) := by
  intro a
  have e := equal (false::List.replicate n false) (true::List.replicate n false) rfl
  have s (u v : Bool) := a (u::v::List.replicate n false) (by simp)
  simp only [signal,List.mem_cons,List.mem_replicate] at s
  apply conflict q _ _ _ _ (diff _ _ _ _ e js)
  · simpa using s false false
  · simpa using s true false
  · simpa using s false true
  · simpa using s true true

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Bank
