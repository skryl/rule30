import Rule30.BobbinWeftCarry

/-! A common-width precursor produces either a high followed by
zeros, or a low pair followed by the entire growing data array. -/
namespace Rule30.ForwardLoom.Bobbin.Weft
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (scan children)
set_option Elab.async false

def Emits (x y : Word) := (scan 0 x).write=0 ∧ children (scan 0 x).ones=y
def originSize (n : Nat) := 50*n+57
def capacity (n : Nat) := 10*n+15
def positive (n : Nat) : Word := P++zeros (10*n+10)
def negative (v : Word) : Word := false::false::bank X 0 (true::v)
def output (good : Bool) (v : Word) := if good then positive v.length else negative v
def swap (b : Bool) := if b then Y++X else X++Y
def precursor (good : Bool) (v : Word) : Word :=
  if good then (P++copies B (10*v.length+10))++zeros 2 else
    (B++B++(true::v).flatMap swap)++zeros (40*v.length+37)

variable {x y u v : Word}

theorem combine (a : Emits x y) (b : Emits u v) : Emits (x++u) (y++v) := by
  rw [Emits,scan.append,a.1]
  exact ⟨b.1,by change children ((scan 0 x).ones++(scan 0 u).ones)=_
                rw [children,List.flatMap_append,←children,←children,a.2,b.2]⟩

theorem ribbon (v : Word) : Emits (v.flatMap swap) (bank X 0 v) := by
  induction v with
  | nil => exact ⟨rfl,rfl⟩
  | cons b v ih =>
    have e : Emits (swap b) (lane X 0 b) := by cases b <;> exact ⟨rfl,rfl⟩
    exact combine e ih

theorem silent (n : Nat) : Emits (copies B n) (zeros n) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => exact combine (x:=B) (y:=[false]) ⟨rfl,rfl⟩ ih

theorem lows (q : Fifo.Digit) (n : Nat) : (scan q (zeros n)).ones=[] := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => exact ih _

theorem pad (e : Emits x y) (n : Nat) : children (scan 0 (x++zeros n)).ones=y := by
  rw [scan.append,e.1]
  change children (_++(scan 0 (zeros n)).ones)=_
  rw [lows,List.append_nil,e.2]

theorem generated (g : Bool) (v : Word) :
    line source (precursor g v) (precursor g v).length=output g v := by
  have h := Fifo.produced (precursor g v) 0
  rw [Nat.zero_add] at h
  refine h.trans ?_
  change children (scan 0 (precursor g v)).ones=_
  cases g
  · exact pad (combine (x:=B++B) (y:=[false,false]) ⟨rfl,rfl⟩ (ribbon (true::v))) _
  exact pad (combine (x:=P) (y:=P) ⟨rfl,rfl⟩ (silent _)) _

theorem rawSize (g : Bool) (v : Word) : (precursor g v).length=originSize v.length := by
  have e (x : Word) : (x.flatMap swap).length=10*x.length := by
    induction x with
    | nil => rfl
    | cons b x ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,
        show (swap b).length=10 by cases b <;> rfl]
      omega
  cases g <;> simp [precursor,e,zeros,copies.length,B,P,originSize,show (swap true).length=10 from rfl] <;> omega

theorem bound (g : Bool) (v : Word) : (output g v).length≤capacity v.length := by
  cases g
  · change (negative v).length≤_
    rw [negative,List.length_cons,List.length_cons,length (m:=X) rfl,List.length_cons]
    unfold capacity width block
    omega
  simp [output,positive,zeros,copies.length,P,capacity]

theorem flag (g : Bool) (v : Word) : ∃ y,output g v=g::y := by
  cases g <;> exact ⟨_,rfl⟩

end Rule30.ForwardLoom.Bobbin.Weft
