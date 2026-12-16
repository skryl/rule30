import Rule30.MovingReelSpoolTwin

/-!
One canonical bank with two runs and one control letter. A slot
contains a token or a label. No padding is needed in the bank.
-/
namespace Rule30.MovingReel.Needle
open DoubleRelay.Bobbin.Track (Alphabet)
open Spool (Frames select)
open DoubleRelay.Bobbin.Track.Twin (odd firstPower parityPower)

inductive Glyph (Q : Type) where
  | x
  | y
  | label (q : Q)
  deriving DecidableEq,Repr

open Glyph
variable {Q : Type} {m : Nat}

def number : Glyph (Fin m) → Nat
  | .x => 0
  | .y => 1
  | .label q => 2+q.val

def alphabet (m : Nat) : Alphabet (Glyph (Fin m)) where
  n := m+2
  id := number
  bound := by
    intro a
    cases a <;> simp [number] <;> omega
  inj := by
    intro a b h
    cases a <;> cases b <;> simp [number] at h ⊢ <;> first | omega | exact Fin.ext h
  all := x::y::(List.finRange m).map label
  complete := by intro a;cases a <;> simp [List.finRange]

def word (s : Two.Config Q) :=
  List.replicate (2^s.x) x ++ List.replicate (2^s.y) y ++ [label s.pc]

def current (w : List (Glyph Q)) : Option Q :=
  match w.getLast? with
  | some (.label q) => some q
  | _ => none

def read (w : List (Glyph Q)) : Option (Two.Config Q) :=
  let a := w.countP (fun z=>match z with | .x => true | _ => false)
  let b := w.countP (fun z=>match z with | .y => true | _ => false)
  (current w).map (fun q=>⟨q,a.log2,b.log2⟩)

theorem length (s : Two.Config Q) : (word s).length=2^s.x+2^s.y+1 := by
  simp [word,Nat.add_assoc]

theorem pointer (s : Two.Config Q) : current (word s)=some s.pc := by
  simp [word,current]

theorem decode (s : Two.Config Q) : read (word s)=some s := by
  rw [read,pointer]
  simp [word,List.countP_replicate,Nat.log2_two_pow]

variable {α : Type}

theorem repeatSelect (a : α) (n : Nat) (b : Bool) (w : Frames α) :
    select b (List.replicate n (some a)++w)=
      List.replicate ((n+(if b then 0 else 1))/2) a++select (b ^^ odd n) w := by
  induction n generalizing b with
  | zero => cases b <;> rfl
  | succ n ih =>
    have g : odd (n+1)=(!(odd n)) := by
      apply Bool.eq_iff_iff.mpr
      simp [odd];omega
    rw [List.replicate_succ,List.cons_append,select,ih,g]
    cases b
    · rw [show n+1+(if false then 0 else 1)=n+0+2 by simp,
        show (n+0+2)/2=(n+0)/2+1 by omega,List.replicate_succ]
      simp
    simp

theorem even (a : α) (n : Nat) (b : Bool) (w : Frames α) :
    select b (List.replicate (2*n) (some a)++w)=List.replicate n a++select b w := by
  rw [repeatSelect,show (2*n+(if b then 0 else 1))/2=n by split <;> omega,
    show odd (2*n)=false by simp [odd]]
  simp

theorem half (a : α) (n : Nat) (w : Frames α) :
    select false (List.replicate (2^n) (some a)++w)=
      List.replicate (2^(n-1)) a++select (decide (n=0)) w := by
  rw [repeatSelect,parityPower]
  simp [firstPower]

end Rule30.MovingReel.Needle
