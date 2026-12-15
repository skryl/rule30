import Rule30.WatchHeadCanalSquareAdvice

/-! Independent raw flags in two dormant positions of each
right-arm writer. The physical U writer bit stays at offset seven. -/
namespace Rule30.SparseTag.Square.Offset
open Tide.Duplex.Challenge (batch long)
open Octet (hole)
open Pivot (domain missing)
set_option maxRecDepth 4500

def unit (b : Bool) : Bits :=
  [false,false,false,false,b,false,false,true,false,b,false,false,false,false]
def blocks : Bits → Bits
  | [] => []
  | b::bs => unit b++blocks bs

def read : Nat → Bits → Bits
  | 0,_ => []
  | k+1,w => w[4]?.getD false::read k (w.drop 14)

def before (n : Nat) := 14*right n
def endAt (n : Nat) := before n+14*armSize n
def put (n : Nat) (xs w : Bits) :=
  w.take (before n)++(blocks xs++w.drop (endAt n))
def clear (n : Nat) (v : Bits) :=
  v.take (before n)++(batch (armSize n)++v.drop (endAt n))
def flags (n : Nat) (v : Bits) := read (armSize n) (v.drop (before n))

theorem extent (xs : Bits) : (blocks xs).length=14*xs.length := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    rw [blocks,List.length_append,show (unit b).length=14 from rfl,ih,List.length_cons]
    omega

theorem echo (xs v : Bits) : read xs.length (blocks xs++v)=xs := by
  induction xs with
  | nil => rfl
  | cons b bs h =>
    rw [List.length_cons,blocks,List.append_assoc,read,
      show ((unit b++(blocks bs++v))[4]?).getD false=b from rfl,
      show (unit b++(blocks bs++v)).drop 14=blocks bs++v from rfl,h]

theorem front (a b : Bits) : (a++b).take a.length=a := List.take_left
theorem back (a b : Bits) : (a++b).drop a.length=b := List.drop_left

variable (n : Nat) (xs w : Bits)

theorem endEq : endAt n+14=size n := by unfold endAt before right size armSize;omega

theorem lengthBefore {x : Bits} (u : x.length=294*volume n) :
    (x++frame (some false)).length=before n := by
  rw [List.length_append,u,show (frame (some false)).length=14 from rfl,before,right];omega

theorem structureAt (p : domain n w) :
    ∃x y,x.length=before n ∧ y.length=14 ∧ w=x++(batch (armSize n)++y) := by
  rcases p with (rfl|⟨i,l,z,rfl⟩)|⟨i,l,rfl⟩
  · exact ⟨_,frame none,lengthBefore n (raisedLength n),rfl,List.append_assoc .. |>.symm⟩
  · exact ⟨_,frame none,lengthBefore n (loweredLength n i z (Nat.le_of_lt l)),rfl,
      List.append_assoc .. |>.symm⟩
  have v : (Pivot.left n i).length=294*volume n := by
    rw [Pivot.left]
    split
    · exact loweredLength n i false l
    exact raisedLength n
  refine ⟨_,hole false,lengthBefore n v,rfl,?_⟩
  simp only [missing,Pivot.prefixBits,List.append_assoc]

theorem split {x y : Bits} (h : x.length=before n) :
    put n xs (x++(batch (armSize n)++y))=x++(blocks xs++y) := by
  rw [put,←h,front,endAt,show before n+14*armSize n=(x++batch (armSize n)).length by
    rw [List.length_append,h,Tide.Duplex.Challenge.long],←List.append_assoc x (batch ..),back]

theorem recover (a : xs.length=armSize n) (p : domain n w) :
    (put n xs w).length=size n ∧ clear n (put n xs w)=w ∧ flags n (put n xs w)=xs := by
  obtain ⟨x,y,l,e,rfl⟩ := structureAt n w p
  rw [split n xs l]
  refine ⟨?_,?_,?_⟩
  · rw [List.length_append,List.length_append,l,extent,a,e,←endEq,endAt];omega
  · rw [clear,←l,front,endAt,show before n+14*armSize n=(x++blocks xs).length by
      rw [List.length_append,l,extent,a],←List.append_assoc x (blocks xs),back]
  rw [flags,←l,back,←a,echo]

end Rule30.SparseTag.Square.Offset
