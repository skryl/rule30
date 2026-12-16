import Rule30.QueueDialBraid
import Rule30.QueueVetoFrontResult

/-! A version of the parity source admitting arbitrarily many exact
full-generation preimages. Each raw bit appears in the valid block
0b00 and its complement later. No popcount is part of the compiler. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fold
open Compass.Pulse (Word)
open QueueVeto
open Braid (expand)
open Ladder (Emits separate)

def chunk (b : Bool) : Word := [false,b,false,false]
def signal (b : Bool) : Word :=
  if b then [true,false,false,true,false,false]
  else [false,true,false,false,true,false]
def chunks : Word → Word
 | [] => []
 | b::w => chunk b++chunks w

def seed (w : Word) (b : Bool) := chunks w++(signal b++chunks (Parity.tail w))
def layer : Nat → Word → Bool → Word
 | 0,w,b => seed w b
 | n+1,w,b => expand (layer n w b)

theorem joined {u v : Word} (h : Braid.Valid u) (g : Braid.Valid v) : Braid.Valid (u++v) := by
  induction h with
  | nil => exact g
  | low _ ih => exact .low ih
  | high _ ih => exact .high ih

variable (w : Word) (b : Bool)

theorem bulk : Braid.Valid (chunks w) := by
  induction w with
  | nil => exact .nil
  | cons b w ih =>
    cases b
    · exact .low (.low (.low (.low ih)))
    exact .low (.high (.low ih))

theorem bridge : Braid.Valid (signal b) := by
  cases b
  · exact .low (.high (.low (.high .nil)))
  exact .high (.low (.high (.low .nil)))

theorem legal (d : Nat) : Braid.Valid (layer d w b) := by
  induction d with
  | zero => exact joined (bulk w) (joined (bridge b) (bulk _))
  | succ n ih => exact Braid.well ih

theorem copy : Emits (chunk b) (Parity.copies b.toNat) := by
  cases b
  · exact Braid.blank 4 rfl
  exact Ladder.generated 0

theorem sequence : Emits (chunks w) (Parity.copies (Parity.total w)) := by
  induction w with
  | nil => intro w;simp [chunks,Parity.copies,Parity.total,iterateSource]
  | cons b w ih =>
    have g := separate (copy b) ih
    cases b <;> simpa [chunks,Parity.copies,Parity.total,Bool.toNat,
      Nat.add_comm 1,List.replicate_succ] using g

theorem carried : Emits (signal b) (Parity.token b) := by
  cases b
  · exact separate (Ladder.generated 0) Ladder.copies
  exact separate Ladder.copies (Ladder.generated 0)

theorem aligned : Emits (seed w b) (Parity.produced w b) :=
  separate (sequence w) (separate (carried b) (sequence _))

theorem regenerated (d : Nat) : Emits (layer (d+1) w b) (layer d w b) :=
  Braid.lifted (legal w b d)

theorem shape : (chunks w).length=4*w.length ∧
    Parity.total (chunks w)=Parity.total w := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons a w ih =>
    rw [chunks,List.length_append,Parity.joined,ih.1,ih.2,Parity.total]
    simp [chunk,Parity.total];omega

theorem stable : (seed w b).length=12*w.length+10 ∧
    Parity.total (seed w b)=2*w.length+3 := by
  simp only [seed,List.length_append,Parity.joined,(shape w).1,(shape w).2,
    (shape (Parity.tail w)).1,(shape (Parity.tail w)).2]
  have a := Parity.filled w
  rw [Parity.padding,Parity.size] at a
  have h : (Parity.tail w).length=2*w.length+1 := by simp [Parity.tail];omega
  rw [h,show (signal b).length=6 by cases b <;> rfl,
    show Parity.total (signal b)=2 by cases b <;> rfl]
  omega

theorem mass {u : Word} (h : Braid.Valid u) :
    (expand u).length+6*Parity.total u=4*u.length ∧
    Parity.total (expand u)+Parity.total u=u.length := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | low _ ih => simp only [expand,List.length_cons,Parity.total,Bool.toNat_false,Bool.toNat_true];omega
  | high _ ih => simp only [expand,List.length_cons,Parity.total,Bool.toNat_false,Bool.toNat_true];omega

theorem uniform (u : Word) (a : Bool) (p : w.length=u.length) (d : Nat) :
    (layer d w b).length=(layer d u a).length ∧
    Parity.total (layer d w b)=Parity.total (layer d u a) := by
  induction d with
  | zero =>
    rw [layer,layer,(stable w b).1,(stable u a).1,(stable w b).2,(stable u a).2,p]
    exact ⟨rfl,rfl⟩
  | succ d ih =>
    have h := mass (legal w b d)
    have g := mass (legal u a d)
    rw [layer,layer]
    omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fold
