import Rule30.WatchHeadCanalOctetReject

/-! Literal trial windows. The same two offsets are used on
every input of this length. No shift, weight or count of its
contents is computed. -/
namespace Rule30.SparseTag.Octet
open Tide.Duplex.Challenge (batch long)

def slot (w : Bits) (j : Nat) := w[14*j+7]?.getD false

theorem offset {x : Bits} {m : Nat} (h : x.length=14*m) (y : Bits) (j : Nat) :
    slot (x++y) (m+j)=slot y j := by
  rw [slot,slot,List.getElem?_append_right (by omega),show 14*(m+j)+7-x.length=14*j+7 by omega]

theorem offset0 {x : Bits} {m : Nat} (h : x.length=14*m) (y : Bits) :
    slot (x++y) m=slot y 0 := offset h y 0

theorem fullAt (m j : Nat) (y : Bits) (l : j<m) :
    slot (batch m++y) j=true := by
  have a : batch m=batch j++(frame (some true)++batch (m-j-1)) := by
    rw [←show batch (m-j-1+1)=frame (some true)++batch (m-j-1) from rfl,
      ←Tide.Duplex.Challenge.plus];congr 1;omega
  rw [a,List.append_assoc,offset0 (long j)]
  rfl

variable (n i : Nat) (z : Bool)

theorem leftIntact (j : Nat) (l : j<n) : slot (intact n) j=true := by
  rw [complete]
  exact fullAt _ _ _ (by omega)

theorem rightAt {w : Bits} (p : promised n w) (j : Nat) (l : j<n) :
    slot w (n+2+j)=true := by
  have h (v : Bits) (r : v.length=14*(n+1)) : slot (v++tail n) (n+2+j)=true := by
    rw [tail,←List.append_assoc,offset (m:=n+2) (by
      rw [List.length_append,r,show (frame (some false)).length=14 from rfl];omega)]
    exact fullAt _ _ _ l
  rcases p with rfl|⟨k,a,b,rfl⟩
  · rw [complete]
    exact h _ (long _)
  rw [defect,←List.append_assoc,←List.append_assoc]
  apply h
  rw [List.length_append,List.length_append,long,long,show (hole b).length=14 from rfl];omega

theorem leftDefect (h : i<n) (j : Nat) (l : j<n) :
    slot (defect n i z) j=decide (j≠i) := by
  rcases Nat.lt_trichotomy j i with a|rfl|a
  · rw [defect,fullAt _ _ _ a,decide_eq_true (Nat.ne_of_lt a)]
  · rw [defect,offset0 (long j),decide_eq_false (by simp)]
    rfl
  rw [defect,←List.append_assoc,show j=i+1+(j-(i+1)) by omega,
    offset (m:=i+1) (by rw [List.length_append,long,show (hole z).length=14 from rfl];omega),
    fullAt _ _ _ (by omega),decide_eq_true (by omega)]

theorem distinct (h : i<n) : defect n i z≠intact n := by
  intro e
  have a := leftDefect n i z h i h
  rw [e,leftIntact n i h,decide_eq_false (by simp)] at a
  cases a

end Rule30.SparseTag.Octet
