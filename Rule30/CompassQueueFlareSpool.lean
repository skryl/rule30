import Rule30.CompassQueueFlareAnchorResult

/-! Cyclic tag pair dynamics for (00, 01). The input contains n ordinary 10 pairs followed by one complementary pair. All original symbols are consumed before the final pass through the generated zeros. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Spool

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

open Mill (slide slideRun slideWord)
open Drift.Scan (yes date)
open Drift.Scan.Switch (mark line testAt arrive watch ring flip field)
open Center (word_bit)
open Center.Reverse (word short)

abbrev Word := List Bool

def program : CTS.Program :=
  ⟨2,by decide,fun p => if p.val=0 then [false,false] else [false,true]⟩
abbrev Cfg := CTS.Config program
def low (w : Word) : Cfg := ⟨(0:Fin 2),w⟩
def high (w : Word) : Cfg := ⟨(1:Fin 2),w⟩
def live (b : Bool) : Word := [false,!b]

def pad : Nat → Word
  | 0 => []
  | n+1 => false::false::pad n
def writes : Nat → Word
  | 0 => []
  | n+1 => true::false::writes n

def wordIn (n : Nat) (b : Bool) := writes n ++ [b,!b]
def initial (n : Nat) (b : Bool) := CTS.initial program (wordIn n b)
def source (n : Nat) (b : Bool) (j : Nat) := iterateSource CTS.next (initial n b) j
def limit (n : Nat) := 2*n+2
def Next (c d : Cfg) := ¬CTS.halted c ∧ CTS.next c=d

def pair (n p : Nat) (b : Bool) : Cfg :=
  if p≤n then low (wordIn (n-p) b ++ pad p)
  else low (pad (limit n-1-p) ++ live b)

def single (n p : Nat) (b : Bool) : Cfg :=
  if p<n then high (false::(wordIn (n-p-1) b ++ pad (p+1)))
  else if p=n then high ((!b)::pad (n+b.toNat))
  else high (if p<limit n-1 then false::(pad (limit n-2-p) ++ live b) else [!b])

theorem pad_end (n : Nat) : pad n++[false,false]=pad (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pad,List.cons_append,List.cons_append,ih];rfl

theorem first_step (w : Word) :
    Next (low (true::w)) (high (w++[false,false])) := ⟨(by intro h;cases h),rfl⟩

theorem first_zero (w : Word) :
    Next (low (false::w)) (high w) := ⟨(by intro h;cases h),rfl⟩

theorem second_step (w : Word) :
    Next (high (true::w)) (low (w++[false,true])) := by
  refine ⟨(by intro h;cases h),?_⟩
  simp only [high,low,CTS.next,program]
  congr 1

theorem second_zero (w : Word) :
    Next (high (false::w)) (low w) := by
  refine ⟨(by intro h;cases h),?_⟩
  simp only [high,low,CTS.next,program]
  congr 1

theorem pair_step (n p : Nat) (b : Bool) : Next (pair n p b) (single n p b) := by
  unfold pair single
  by_cases h : p<n
  · rw [if_pos (by omega : p≤n),if_pos h,wordIn,show n-p=n-p-1+1 by omega,writes,
      List.cons_append,List.cons_append,List.cons_append,List.cons_append]
    have v := first_step (false::((writes (n-p-1) ++ [b,!b]) ++ pad p))
    rw [List.cons_append,List.append_assoc _ (pad p) [false,false],pad_end] at v
    rw [Nat.add_sub_cancel]
    exact v
  by_cases e : p=n
  · subst p
    rw [if_pos (by omega),if_neg h,if_pos rfl,wordIn,Nat.sub_self,writes]
    cases b
    · exact first_zero (true::pad n)
    have v := first_step (false::pad n)
    rw [List.cons_append,pad_end] at v
    exact v
  rw [if_neg (by omega : ¬p≤n),if_neg h,if_neg e]
  split
  · rw [show limit n-1-p=limit n-2-p+1 by omega,pad]
    exact first_zero _
  rw [show limit n-1-p=0 by omega,pad]
  exact first_zero _

theorem single_step (n p : Nat) (b : Bool) (h : p<limit n-1 ∨ b=false) :
    Next (single n p b) (pair n (p+1) b) := by
  unfold single pair
  by_cases l : p<n
  · rw [if_pos l,if_pos (by omega),show n-(p+1)=n-p-1 by omega]
    exact second_zero _
  by_cases g : p=n
  · subst p
    rw [if_neg l,if_pos rfl,if_neg (by omega),show limit n-1-(n+1)=n by unfold limit;omega]
    cases b
    · exact second_step (pad n)
    change Next (high (false::pad (n+1))) (low (pad n++[false,false]))
    rw [pad_end];exact second_zero (pad (n+1))
  rw [if_neg l,if_neg g,if_neg (by omega : ¬p+1≤n)]
  split
  · rw [show limit n-1-(p+1)=limit n-2-p by omega]
    exact second_zero _
  rw [show limit n-1-(p+1)=0 by omega,pad]
  by_cases u : b=false
  · subst b;exact second_step []
  have v := h.resolve_right u
  exact False.elim (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Spool
