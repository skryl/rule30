import Rule30.WatchHeadCanalSquareReject

/-! One raw bit from each grid position and a distinct right-arm
bit. Their indices depend only on the size parameter. -/
namespace Rule30.SparseTag.Square
open Tide.Duplex.Challenge (batch long)
open Octet (slot hole)
set_option maxRecDepth 4500

def offset (n : Nat) :=
  (copies (writer n) (side n)).length+(copies (hole true) (side n)).length+7
def probeAt (n i : Nat) := (grid n i).length+offset n
def probeBit (n : Nat) (w : Bits) (i : Nat) := w[probeAt n i]?.getD false

variable (n i : Nat) (z : Bool)

theorem indexEq : probeAt n i=(earlier n i).length+7 := by
  rw [probeAt,offset,earlier,List.length_append,List.length_append];omega

theorem header (v : Bits) : probeBit n (full n++v) 0=true := by
  have b : copies (writer n) (2*side n)=
      copies (writer n) (side n)++(writer n++copies (writer n) n) := by
    rw [show 2*side n=side n+side n by omega,join]
    rfl
  rw [probeBit,probeAt,show (grid n 0).length=0 from rfl,Nat.zero_add,offset,
      full,b,List.append_assoc,List.append_assoc,List.getElem?_append_right (by omega),
      show (copies (writer n) (side n)).length+(copies (hole true) (side n)).length+7-
        (copies (writer n) (side n)).length=(copies (hole true) (side n)).length+7 by omega,
      writer,pack]
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  rfl

theorem shift {v : Bits} (x : Bits) (a : v.length=(grid n i).length) (k : Nat) :
    probeBit n (v++x) (i+k)=probeBit n x k := by
  have e : probeAt n (i+k)=v.length+probeAt n k := by
    rw [probeAt,probeAt,a,grid,join,List.length_append,←Nat.add_assoc]
    rfl
  rw [probeBit,e,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  rfl

theorem found (k : Nat) (v : Bits) (l : i<k) : probeBit n (grid n k++v) i=true := by
  have a : grid n k=grid n i++(full n++grid n (k-i-1)) := by
    unfold grid
    rw [←show copies (full n) (k-i-1+1)=full n++copies (full n) (k-i-1) from rfl,
      ←join,show i+(k-i-1+1)=k by omega]
  rw [a,List.append_assoc,List.append_assoc]
  exact (shift n i _ rfl 0).trans (header n _)

theorem leftIntact (j : Nat) (l : j<n) : probeBit n (intact n) j=true := by
  rw [intact,raised,List.append_assoc]
  exact found n j _ _ (by unfold side;omega)

theorem rightAt {w : Bits} (p : promised n w) (j : Nat) (l : j<n) :
    slot w (right n+j)=true := by
  have h (v : Bits) (r : v.length=294*volume n) : slot (v++tail n) (right n+j)=true := by
    rw [tail,←List.append_assoc,Octet.offset (m:=right n) (by
      rw [List.length_append,r,show (frame (some false)).length=14 from rfl,right];omega)]
    exact Octet.fullAt _ _ _ (Nat.lt_trans l (sideFit n))
  rcases p with rfl|⟨k,a,b,rfl⟩
  · exact h _ (raisedLength _)
  exact h _ (loweredLength _ _ _ (Nat.le_of_lt a))

theorem leftDefect (h : i<n) (j : Nat) (l : j<n) :
    probeBit n (defect n i z) j=decide (j≠i) := by
  rcases Nat.lt_trichotomy j i with a|rfl|a
  · rw [defect,lowered,List.append_assoc,found n _ _ _ a,decide_eq_true (Nat.ne_of_lt a)]
  · rw [probeBit,indexEq,firstShort,List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left,decide_eq_false (by simp)]
    rfl
  have e : (grid n i++short n z).length=(grid n (i+1)).length := by
    rw [List.length_append,shortLength,gridLength,gridLength,Nat.add_mul,Nat.one_mul]
    omega
  rw [defect,lowered,←List.append_assoc, List.append_assoc (grid n i++short n z),
    List.append_assoc (grid n (n-i)),show j=i+1+(j-(i+1)) by omega,shift n (i+1) _ e,
    found _ _ _ _ (by omega),decide_eq_true (by omega)]

theorem distinct (h : i<n) : defect n i z≠intact n := by
  intro e
  have a := leftDefect n i z h i h
  rw [e,leftIntact n i h,decide_eq_false (by simp)] at a
  cases a

end Rule30.SparseTag.Square
