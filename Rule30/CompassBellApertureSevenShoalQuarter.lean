import Rule30.CompassBellApertureSevenShoalCuts
import Rule30.WatchQuarterCode

/-!
Two counts, a moving binary register and an arbitrary continuation.
The prepared binary prefix depends only on the left program and
the common clock. The suffix depends only on right count and data.
-/
namespace Rule30.Watched.Control.Seven.Edge.Shoal
open Tag (Bits)
open Gates (Op)
open Store (Instruction verdict)
open Twelve.Quarter.Pair (Has)

namespace Counter

def program (g : Op) (n : Nat) (ops : List Instruction) := Twelve.Quarter.instructions g n (Store.train ops Control.probe)
def right (m x : Nat) := Twelve.pack (m+4) x
def size (g : Op) (n m x : Nat) (ops : List Instruction) := extent (program g n ops) (right m x)
def tape (k : Nat) (g : Op) (n m x : Nat) (ops : List Instruction) :=
  input k (program g n ops) (right m x)
def row (g : Op) (n m x : Nat) (ops : List Instruction) := Twelve.Quarter.full g (m+4) (n+4) x ops

theorem cut (k : Nat) (g : Op) (n m x : Nat) (ops : List Instruction) :
    tape k g n m x ops=commands k (program g n ops)++payload (right m x) := layout _ _ _

variable {g : Op} {n m x k : Nat} {ops : List Instruction} {a b : Bool}

theorem legal (u : size g n m x ops≤2^k) : Legal k (program g n ops) (right m x) := by
  refine ⟨?_,u⟩
  rw [program,Twelve.Quarter.duration]
  omega

theorem path (u : size g n m x ops≤2^k) :
    ∃ h r,Path (tape k g n m x ops) (row g n m x ops) h r := by
  rw [row,Twelve.Quarter.right_word]
  exact (legal u).path

theorem encoded (k : Nat) (g : Op) (n m x : Nat) (ops : List Instruction) :
    (code 0).row (tape k g n m x ops)=shift (row g n m x ops) := by
  rw [row,Twelve.Quarter.right_word,tape,Shoal.encoded]
  · rfl
  rw [program,Twelve.Quarter.duration]
  omega

def value (g : Op) (a b : Bool) (m : Nat) :=
  Gates.result g (Twelve.Quarter.first (!a) m) (Twelve.Quarter.second (!a) (a==b) m)

def event (g : Op) (n m : Nat) (a b : Bool) (ops : List Instruction) : Option Nat :=
  if m<n then some (30*m+120)
  else if n<m then some (30*n+121)
  else (verdict ops (value g a b m)).map (fun i => 30*m+184+(100*i+1))

theorem runs (h : Has x a b) (g : Op) (n m : Nat) (ops : List Instruction) :
    match event g n m a b ops with
    | none => ¬alarm.eventually (row g n m x ops)
    | some j => Control.First (row g n m x ops) j := by
  have e := Twelve.Quarter.Pair.schedule h g m n ops
  dsimp only at e
  rw [event]
  by_cases c : m<n
  · rw [if_pos c] at e ⊢
    exact e
  rw [if_neg c] at e ⊢
  by_cases f : n<m
  · rw [if_pos f] at e ⊢
    exact e
  rw [if_neg f] at e ⊢
  unfold value
  cases z : verdict ops (Gates.result g (Twelve.Quarter.first (!a) m)
      (Twelve.Quarter.second (!a) (a==b) m)) <;> rw [z] at e <;> exact e

theorem both (h : Has x a b) (u : size g n m x ops≤2^k) :
    ∃ j r,Path (tape k g n m x ops) (row g n m x ops) j r ∧
      match event g n m a b ops with
      | none => ¬reaches (tape k g n m x ops) ∧ ¬empty (tape k g n m x ops)
      | some i => First (tape k g n m x ops) (r i) ∧ empty (tape k g n m x ops) := by
  obtain ⟨j,r,p⟩ := path u
  refine ⟨j,r,p,?_⟩
  have q := runs h g n m ops
  cases e : event g n m a b ops <;> rw [e] at q
  · exact ⟨mt p.correct.mp q,mt ((compilation _).symm.trans p.correct).mp q⟩
  exact ⟨p.impulse q,(compilation _).mp (p.correct.mpr ⟨_,q.1⟩)⟩

theorem exact (h : Has x a b) (u : size g n m x ops≤2^k) :
    reaches (tape k g n m x ops) ↔ event g n m a b ops≠none := by
  obtain ⟨_,r,_,e⟩ := both h u
  cases q : event g n m a b ops <;> rw [q] at e
  · exact iff_of_false e.1 (fun z => z rfl)
  exact iff_of_true ⟨_,e.1.1⟩ (by simp)

end Counter
end Rule30.Watched.Control.Seven.Edge.Shoal
