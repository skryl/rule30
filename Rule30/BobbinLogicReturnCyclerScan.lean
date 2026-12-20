import Rule30.BobbinLogicReturnCycler

/-! A scan with live five-way branches. Moves and locations are
concatenated without a per-position clock. An undo segment contains
one local complement per move and restores the starting position. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler
open Action (rep)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 16000

def plus (d : Digit) := Reel.ticks 3 d.val
def minus (d : Digit) := Reel.ticks 3 (5-d.val)

theorem up (m : Mode) (i d : Digit) :
    Sends (packet m i) (plus d) (packet m (i+d)) [] := by
  have a : send i (plus d)=⟨i+d,[]⟩ := by decide +revert +kernel
  exact (Sends.row a).thenRun (Sends.empty _)

theorem down (m : Mode) (i d : Digit) :
    Sends (packet m (i+d)) (minus d) (packet m i) [] := by
  have a : send (i+d) (minus d)=⟨i,[]⟩ := by decide +revert +kernel
  exact (Sends.row a).thenRun (Sends.empty _)

def cell (k : Digit) (n : Nat) :=
  plus (2-k) ++ rep sample n ++ minus (2-k)

theorem repEmpty (n : Nat) : rep [] n=[] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,ih];rfl

theorem read (m : Mode) (i k : Digit) (n : Nat) :
    Sends (packet m i) (cell k n) (packet m i)
      (rep (result m) (if i=k then n else 0)) := by
  have a := Scale.copies (sample_ok m (i+(2-k))) n
  have b := ((up m i (2-k)).join a).join (down m i (2-k))
  have e : i+(2-k)=2 ↔ i=k := (by decide +kernel : ∀ i k : Digit, i+(2-k)=2 ↔ i=k) i k
  simp only [List.nil_append,List.append_nil,e] at b
  by_cases h : i=k
  · rw [if_pos h] at b ⊢
    exact b
  · rw [if_neg h,repEmpty] at b
    rw [if_neg h,rep]
    exact b

inductive Step where
  | move : Digit → Step
  | test : Digit → Nat → Step

abbrev Script := List Step

def front : Script → Tape
  | [] => []
  | .move d::xs => plus d ++ front xs
  | .test k n::xs => cell k n ++ front xs

def rear : Script → Tape
  | [] => []
  | .move d::xs => rear xs ++ minus d
  | .test _ _::xs => rear xs

def total (i : Digit) : Script → Nat
  | [] => 0
  | .move d::xs => total (i+d) xs
  | .test k n::xs => (if i=k then n else 0) + total i xs

def scanWord (xs : Script) := front xs ++ rear xs

theorem scan (m : Mode) (i : Digit) (xs : Script) :
    Sends (packet m i) (scanWord xs) (packet m i) (rep (result m) (total i xs)) := by
  induction xs generalizing i with
  | nil => exact Sends.empty _
  | cons x xs ih =>
    cases x with
    | move d =>
      have a := ((up m i d).join (ih (i+d))).join (down m i d)
      simpa only [scanWord,front,rear,total,List.append_assoc,List.nil_append,List.append_nil]
        using a
    | test k n =>
      rw [total,Action.rep.add]
      have a := (read m i k n).join (ih i)
      simpa only [scanWord,front,rear,List.append_assoc] using a

def cost : Script → Nat
  | [] => 0
  | .move _::xs => 1 + cost xs
  | .test _ n::xs => 1 + n + cost xs

theorem gaps (d : Digit) : (plus d).length+(minus d).length=5 := by
  rw [plus,minus,Reel.ticks_size,Reel.ticks_size];omega

theorem copies (n : Nat) : (rep sample n).length=5*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,List.length_append,ih,show sample.length=5 by rfl];omega

theorem scan_size (xs : Script) : (scanWord xs).length=5*cost xs := by
  unfold scanWord
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_append] at ih
    cases x with
    | move d =>
      simp only [cost,front,rear,List.length_append]
      have h := gaps d
      omega
    | test k n =>
      simp only [cost,front,rear,List.length_append,cell,copies]
      have h := gaps (2-k)
      omega

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler
