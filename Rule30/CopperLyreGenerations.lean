import Rule30.CopperLyreRelay

/-! Every generation on a marked execution starts with the same low prefix. Its first flag doubles, giving the first two flags of the next generation. -/
namespace Rule30.Copper.Lyre
open Rotor.Front.Pair.Compass
open Queue.Flare
open Queue.Flare.Drift
open Queue.Flare.Drift.Meet
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Center.Reverse (word)
set_option Elab.async false

open CTS (Program Config initial next)

def copies (b : Bool) : Word := if b then [true,true] else [false]
def expand (w : Word) := w.flatMap copies
def level (w : Word) : Nat → Word
  | 0 => w
  | k+1 => expand (level w k)

def start (w : Word) : Nat → Nat
  | 0 => w.length
  | k+1 => start w k+(level w k).length

theorem rewrite (w : Word) : children (expand w)=grandchildren w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [show expand (b::w)=copies b++expand w from rfl,
      show children (copies b++expand w)=children (copies b)++children (expand w) from
        List.flatMap_append,ih]
    cases b <;> rfl

theorem sweepAgain (w : Word) (k i : Nat) :
    source w (start w k+i)=pops (children (level w k)) i := by
  induction k generalizing i with
  | zero => exact regenerated w i
  | succ k ih =>
    rw [start,Nat.add_assoc,ih,level,rewrite]
    have h := twice (level w k) []
    rw [List.append_nil,List.nil_append] at h
    exact split _ _ _ _ h

theorem size (w : Word) : w.length≤(expand w).length ∧ (expand w).length≤2*w.length := by
  induction w with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons b w ih =>
    rw [List.length_cons,show expand (b::w)=copies b++expand w from rfl,List.length_append]
    have e : 1≤(copies b).length ∧ (copies b).length≤2 := by cases b <;> decide
    omega

theorem limit (w : Word) (k : Nat) :
    w.length≤(level w k).length ∧ (level w k).length≤2^k*w.length ∧
    start w k≤2^k*w.length := by
  induction k with
  | zero => simp [level,start]
  | succ k ih =>
    rw [start,level,Nat.pow_succ',Nat.mul_assoc]
    have h := size (level w k)
    omega

theorem grow (w : Word) (k m : Nat) (h : 0<w.length) (e : k<m) :
    start w k<start w m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [start]
    have a := (limit w m).1
    by_cases b : k=m
    · rw [b];omega
    have z := ih (by omega)
    omega

variable {w u : Word} {j i : Nat}

theorem lineage (e : w=zeros j++true::u) (k : Nat) :
    ∃v,level w k=zeros j++true::v := by
  induction k with
  | zero => exact ⟨_,e⟩
  | succ k ih =>
    obtain ⟨v,z⟩ := ih
    have h : expand (zeros j)=zeros j := by
      clear e z
      induction j with
      | zero => rfl
      | succ j r =>
        rw [zerosStep,show expand (false::zeros j)=false::expand (zeros j) from rfl]
        rw [r]
    rw [level,z,show expand (zeros j++true::v)=expand (zeros j)++expand (true::v) from
      List.flatMap_append,h]
    exact ⟨true::expand v,rfl⟩

theorem sourceHead (e : w=zeros j++true::u) (k : Nat) (h : i≤j) :
    Head w (start w k+i) (if i=j then flag else low) := by
  obtain ⟨v,d⟩ := lineage e k
  by_cases b : i=j
  · rw [b,if_pos rfl]
    obtain ⟨z,g,_⟩ := parent d
    rw [regenerated] at g
    exact ⟨_,by rw [sweepAgain,g]⟩
  rw [if_neg b]
  obtain ⟨r,g⟩ := (before d (i:=i) (by omega)).1
  rw [regenerated] at g
  exact ⟨_,by rw [sweepAgain,g]⟩

end Rule30.Copper.Lyre
