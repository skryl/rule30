import Rule30.PentaHeddleSweep

/-! One exceptional sender in a cyclic tag stream. Every three-letter block before and after that sender writes a fresh neutral block. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Letter
open HiddenTile.Ivy.Fifo (Word line table)
open Penta.Heddle (block count move)
open Penta.Veil (issue update earlier_live)

def send (b : Bool) : Word := [!b,false,b]
def reply (b : Bool) : Word := [true,b,false]
def neutral : Word := [true,false,false]
def pad (n : Nat) := block neutral n
def input (n i : Nat) (b : Bool) := pad i ++ (send b ++ pad (n-i-1))
def mail : CTS.Program where
  size := 3
  positive := by decide
  rules j := if j.val=0 then neutral else if j.val=1 then [false] else reply true
def tape (w : Word) (k : Nat) := line mail w k
def halts (w : Word) := Halts CTS.next CTS.halted (CTS.initial mail w)

theorem even (i : Nat) : table mail (3*i)=neutral := by
  change (if 3*i%3=0 then _ else if 3*i%3=1 then _ else _)=_
  rw [if_pos (by omega)]

theorem middle (i : Nat) : table mail (3*i+1)=[false] := by
  change (if (3*i+1)%3=0 then _ else if (3*i+1)%3=1 then _ else _)=_
  rw [if_neg (by omega),if_pos (by omega)]

theorem last (i : Nat) : table mail (3*i+2)=reply true := by
  change (if (3*i+2)%3=0 then _ else if (3*i+2)%3=1 then _ else _)=_
  rw [if_neg (by omega),if_neg (by omega)]

def post (k : Nat) (b : Bool) := issue mail k b
variable {w v : Word} {k : Nat} {a b c : Bool}

theorem one (h : tape w k=a::v) : tape w (k+1)=v++post k a :=
  update _ _ _ _ _ h

theorem two (h : tape w k=a::b::v) : tape w (k+2)=v++(post k a++post (k+1) b) := by
  have q := one h
  rw [List.cons_append] at q
  rw [show k+2=k+1+1 by omega,one q,List.append_assoc]

theorem three (h : tape w k=[a,b,c]++v) :
    tape w (k+3)=v++(post k a++post (k+1) b++post (k+2) c) := by
  have q := two (a:=a) (b:=b) (v:=c::v) h
  rw [List.cons_append] at q
  rw [show k+3=k+2+1 by omega,one q,List.append_assoc]

theorem heads (h : tape w k=[a,b,c]++v) :
    (tape w k).head?=some a ∧ (tape w (k+1)).head?=some b ∧
    (tape w (k+2)).head?=some c := by
  have q := one (a:=a) (v:=b::c::v) h
  have r := two (a:=a) (b:=b) (v:=c::v) h
  rw [h,q,r]
  exact ⟨rfl,rfl,rfl⟩

theorem write {i : Nat} (b : Bool) (h : tape w (3*i)=send b++v) :
    tape w (3*(i+1))=v++reply b := by
  rw [show 3*(i+1)=3*i+3 by omega,
      three (a:=!b) (b:=false) (c:=b) h]
  simp only [post,issue,even,middle,last]
  cases b <;> rfl

theorem countPad (n : Nat) : (pad n).length=3*n := by
  rw [pad,count,Nat.mul_comm];rfl

theorem together (m n : Nat) : pad m++pad n=pad (m+n) := by
  induction m with
  | zero => rw [Nat.zero_add];rfl
  | succ m ih =>
    change (neutral++pad m)++pad n=_
    rw [List.append_assoc,ih,Nat.succ_add];rfl

/-- A neutral triple deletes its three letters and appends 100.
An arbitrary pending word v is preserved in order. -/
theorem rotate (n i : Nat) (h : tape w (3*i)=pad n++v) :
    tape w (3*(i+n))=v++pad n := by
  induction n generalizing i v with
  | zero => rw [Nat.add_zero,h];simp [pad,block]
  | succ n ih =>
    change tape w (3*i)=(neutral++pad n)++v at h
    rw [List.append_assoc] at h
    have q := write (v:=pad n++v) false h
    rw [List.append_assoc] at q
    have a := ih (i+1) q
    rw [show i+1+n=i+(n+1) by omega,List.append_assoc] at a
    exact a

theorem part (i j : Nat) (l : j≤i) (h : tape w (3*k)=pad i++v) :
    tape w (3*(k+j))=pad (i-j)++(v++pad j) := by
  rw [show pad i=pad j++pad (i-j) by rw [together];congr 1;omega,List.append_assoc] at h
  rw [rotate j k h,List.append_assoc]

variable {n i j : Nat}

def partAt (w : Word) (k : Nat) :=
  [(tape w (3*k)).head?.getD false,(tape w (3*k+1)).head?.getD false,
   (tape w (3*k+2)).head?.getD false]

theorem partRead (h : tape w (3*k)=[a,b,c]++v) :
    partAt w k=[a,b,c] := by
  obtain ⟨p,q,r⟩ := heads h
  rw [partAt,p,q,r];rfl

theorem start (n i : Nat) (b : Bool) :
    tape (input n i b) (3*0)=pad i++(send b++pad (n-i-1)) := rfl

theorem current (l : i<n) (b : Bool) :
    tape (input n i b) (3*i)=send b++pad (n-1) := by
  have m := rotate i 0 (start n i b)
  rw [Nat.zero_add,List.append_assoc,together,show n-i-1+i=n-1 by omega] at m
  exact m

theorem receipt (l : i<n) (b : Bool) :
    tape (input n i b) (3*(n+i))=reply b++pad (n-1) := by
  have k := write b (current l b)
  have m := rotate (n-1) (i+1) k
  rwa [show i+1+(n-1)=n+i by omega] at m

theorem before (e : j<i) (b : Bool) (n : Nat) :
    partAt (input n i b) j=neutral := by
  have h := part i j (by omega) (start n i b)
  rw [Nat.zero_add,show i-j=i-j-1+1 by omega] at h
  change _=(neutral++pad (i-j-1))++_ at h
  rw [List.append_assoc] at h
  exact partRead (a:=true) (b:=false) (c:=false) h

theorem between (l : i<n) (u : i<j) (e : j<n+i) (b : Bool) :
    partAt (input n i b) j=neutral := by
  have h := part (n-1) (j-(i+1)) (by omega) (write b (current l b))
  rw [show i+1+(j-(i+1))=j by omega,show n-1-(j-(i+1))=n+i-j-1+1 by omega] at h
  change _=(neutral++pad (n+i-j-1))++_ at h
  rw [List.append_assoc] at h
  exact partRead (a:=true) (b:=false) (c:=false) h

/-- The raw high at the sender's third contact issues 110. Its
middle bit lands exactly at the receiver rank, computed here
from the actual intervening queue length. -/
theorem address (l : i<n) :
    let w := input n i true
    (tape w (3*i+2)).head?=some true ∧ post (3*i+2) true=reply true ∧
    3*i+2+(tape w (3*i+2)).length+1=3*(n+i)+1 ∧
    (tape w (3*(n+i)+1)).head?=some true := by
  dsimp only
  have m := two (a:=false) (b:=false) (v:=true::pad (n-1)) (current l true)
  have r := heads (a:=true) (b:=true) (c:=false) (receipt l true)
  refine ⟨by rw [m];rfl,?_,?_,r.2.1⟩
  · rw [post,issue,last];rfl
  rw [m,List.length_append,List.length_cons,countPad]
  change 3*i+2+(3*(n-1)+1+0)+1=_
  omega

end Letter

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
