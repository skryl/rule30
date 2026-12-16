import Rule30.DoubleRelayBobbinTrackSoloFenceReefDuoFace
import Rule30.DoubleRelayBobbinTrackSoloFenceReefLetterArray

/-! A three-rule cyclic tag with variable nonempty issue lengths. The true FIFO rank is the initial width plus one per earlier packet and one extra per earlier long packet. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Duo
open HiddenTile.Ivy.Fifo (line table)
open Penta.Veil (issue update)
open Letter.Array (group snoc count)
abbrev Data := Nat → Bool × Bool

def program : CTS.Program where
  size := 3
  positive := by decide
  rules j := if j.val=0 then [false] else [true,decide (j.val=1)]

def cmd (p : Data) (i : Nat) := instruction (p i).1 (p i).2
def msg (p : Data) (i : Nat) := parse (p i).1 (p i).2
def input (p : Data) (n : Nat) := group (cmd p) 0 n
def sentWord (p : Data) (i : Nat) := group (msg p) 0 i
def lineAt (w : Word) (k : Nat) := line program w k
def current (p : Data) (n i : Nat) := lineAt (input p n) (3*i)
def appendAt (j : Nat) (b : Bool) := Penta.Veil.issue program j b

def amount (p : Data) : Nat → Nat
  | 0 => 0
  | i+1 => amount p i + (p i).1.toNat

def rank (p : Data) (n i : Nat) := 3*n+i+amount p i

theorem phase0 (i : Nat) : table program (3*i)=[false] := by
  change (if 3*i%3=0 then _ else _)=_
  rw [if_pos (by omega)]

theorem phase1 (i : Nat) : table program (3*i+1)=[true,true] := by
  change (if (3*i+1)%3=0 then _ else [true,decide ((3*i+1)%3=1)])=_
  rw [if_neg (by omega),decide_eq_true (by omega)]

theorem phase2 (i : Nat) : table program (3*i+2)=[true,false] := by
  change (if (3*i+2)%3=0 then _ else [true,decide ((3*i+2)%3=1)])=_
  rw [if_neg (by omega),decide_eq_false (by omega)]

theorem select (i : Nat) (q b : Bool) :
    appendAt (3*i) (!q)++appendAt (3*i+1) (q && b)++appendAt (3*i+2) (q && !b)=
      parse q b := by
  simp only [appendAt,Penta.Veil.issue,phase0,phase1,phase2]
  cases q <;> cases b <;> rfl

variable {w v : Word} {p : Data} {i j n k : Nat} {a b c : Bool}

theorem pop (h : lineAt w k=a::v) : lineAt w (k+1)=v++appendAt k a :=
  update _ _ _ _ _ h

theorem pair (h : lineAt w k=a::b::v) :
    lineAt w (k+2)=v++(appendAt k a++appendAt (k+1) b) := by
  have q := pop h
  rw [List.cons_append] at q
  rw [show k+2=k+1+1 by omega,pop q,List.append_assoc]

theorem advance (h : lineAt w (3*i)=cmd p i++v) :
    lineAt w (3*(i+1))=v++msg p i := by
  have q := pair (a:=!(p i).1) (b:=(p i).1 && (p i).2)
    (v:=((p i).1 && !(p i).2)::v) h
  rw [List.cons_append] at q
  rw [show 3*(i+1)=3*i+2+1 by omega,pop q,List.append_assoc,select]
  rfl

theorem stage (p : Data) (e : i≤n) :
    current p n i=group (cmd p) i (n-i)++sentWord p i := by
  induction i with
  | zero => rw [show sentWord p 0=[] by rfl,List.append_nil];rfl
  | succ i ih =>
    have h := ih (by omega)
    rw [show n-i=n-(i+1)+1 by omega,group,List.append_assoc] at h
    have q := advance (i:=i) (w:=input p n) h
    rw [current,q,List.append_assoc,sentWord,sentWord,snoc,Nat.zero_add]

theorem midway (p : Data) (n : Nat) : current p n n=sentWord p n := by
  rw [stage p (by omega),Nat.sub_self];rfl

theorem sizeMsg (p : Data) (i : Nat) : (msg p i).length=1+(p i).1.toNat := by
  unfold msg
  cases (p i).1 <;> rfl

theorem mass (p : Data) (i : Nat) : (sentWord p i).length=i+amount p i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [sentWord,snoc,Nat.zero_add,List.length_append,sizeMsg,amount]
    unfold sentWord at ih
    omega

theorem size (p : Data) (e : i≤n) :
    (current p n i).length=3*(n-i)+i+amount p i := by
  rw [stage p e,List.length_append,mass,count _ (by intro k;rfl)]
  omega

theorem address (p : Data) (e : i<n) :
    3*i+(current p n i).length=rank p n i := by
  rw [size _ (by omega),rank]
  omega

theorem following (p : Data) (n i : Nat) :
    rank p n (i+1)=rank p n i+(msg p i).length := by
  rw [rank,rank,amount,sizeMsg];omega

end Duo

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
