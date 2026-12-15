import Rule30.DoubleTapePentAdderEdit
import Rule30.DoubleTapeRemoteDebit

/-!
The fixed 64-site detector reads overflow, strict comparison or
weak comparison. The two words have arbitrary common width.
All columns are processed by one physical rewrite pass.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote.Adder
open Two.Feedback
open Five.Add (Column)
open Five.Add.Word (X Y)
open Five.PairLatch (value)
open Pent.Rewrite.Report renaming duration → ticks
set_option Elab.async false

def program (k : Nat) (w : List Column) := [Pent.Adder.op k w]
def row (k : Nat) (w : List Column) (b : Bool) := input (program k w) (Pent.Adder.phase b)
def source (k : Nat) (w : List Column) (b : Bool) := lab (program k w) (row k w b)
def day (k : Nat) (w : List Column) := delay (program k w)
def output (k : Nat) (w : List Column) (b : Bool) :=
  Pent.Adder.read (source k w b) k Five.Add.result w.length

theorem duration (k : Nat) (w : List Column) :
    ticks (program k w)=Pent.Adder.time k w.length := by
  rw [program,ticks,Pent.Adder.period,ticks,Nat.add_zero]

theorem ready (k : Nat) (w : List Column) (b : Bool) :
    Pent.Adder.Ready (source k w b) k w Five.Velocity.arm b := by
  have a : Ready (program k w) (source k w b) (Pent.Adder.phase b) := by
    rw [source,row,local_row]
    exact loaded _ _
  exact ⟨a.1,Pent.Rewrite.at_phase a.2⟩

theorem measured (k : Nat) (w : List Column) (b : Bool) :
    value (output k w b)=(X w+Y w+b.toNat)%2^w.length := (ready k w b).total.1

theorem verdict (k : Nat) (w : List Column) (b : Bool) :
    Pent.Rewrite.Report.result (program k w) (Pent.Adder.phase b)=0 ↔
      2^w.length≤X w+Y w+b.toNat := by
  change (Pent.Adder.op k w).next (Pent.Rewrite.active (Pent.Adder.phase b))=0 ↔ _
  rw [Pent.Adder.active,Pent.Adder.response]
  change _ ↔ 2^w.length≤Five.Add.Word.total w b
  rw [←Five.Add.Word.overflow]
  cases Five.Add.Word.carry w b <;> decide

theorem first (k : Nat) (w : List Column) (b : Bool) (t : Nat) :
    First (row k w b) t ↔ t=day k w ∧ 2^w.length≤X w+Y w+b.toNat := by
  rw [row,Remote.first,verdict]
  rfl

theorem detects (k : Nat) (w : List Column) (b : Bool) :
    alarm.eventually (row k w b) ↔ 2^w.length≤X w+Y w+b.toNat := by
  rw [row,Remote.detect,verdict]

def complement (w : List Column) := w.map fun u => (⟨u.x,!u.y⟩ : Column)

theorem mirror (w : List Column) :
    (complement w).length=w.length ∧ X (complement w)=X w ∧
    Y (complement w)+Y w+1=2^w.length := by
  induction w with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons u w ih =>
    obtain ⟨a,b,c⟩ := ih
    rw [show complement (u::w)=⟨u.x,!u.y⟩::complement w by rfl,
      List.length_cons,List.length_cons,a,Nat.pow_succ]
    simp only [X,Y,Five.Add.Word.xBits,Five.Add.Word.yBits,List.map_cons,value] at b c ⊢
    cases u.y <;> simp [b] <;> omega

theorem compare (k : Nat) (w : List Column) (b : Bool) :
    alarm.eventually (row k (complement w) b) ↔ if b then Y w≤X w else Y w<X w := by
  obtain ⟨a,e,g⟩ := mirror w
  rw [detects,a,e]
  cases b <;> simp <;> omega

theorem subtract (k : Nat) (w : List Column) :
    value (output k (complement w) true)=(2^w.length+X w-Y w)%2^w.length := by
  obtain ⟨a,e,g⟩ := mirror w
  rw [measured,a,e,show true.toNat=1 by rfl]
  congr 1;omega

def digits (x y : Nat) : Nat → List Column
  | 0 => []
  | n+1 => ⟨decide (x%2=1),decide (y%2=1)⟩::digits (x/2) (y/2) n

theorem literal (x y n : Nat) (a : x<2^n) (b : y<2^n) :
    (digits x y n).length=n ∧ X (digits x y n)=x ∧ Y (digits x y n)=y := by
  induction n generalizing x y with
  | zero =>
    simp only [Nat.pow_zero] at a b
    rw [show x=0 by omega,show y=0 by omega]
    exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    rw [Nat.pow_succ] at a b
    obtain ⟨l,r,s⟩ := ih (x/2) (y/2) (by omega) (by omega)
    rw [digits,List.length_cons,l]
    simp only [X,Y,Five.Add.Word.xBits,Five.Add.Word.yBits,List.map_cons,value] at r s ⊢
    rw [r,s]
    have odd (x : Nat) : (decide (x%2=1)).toNat=x%2 := by
      by_cases h : x%2=1
      · rw [h];rfl
      rw [decide_eq_false h]
      change 0=_
      omega
    rw [odd,odd]
    exact ⟨trivial,Nat.mod_add_div x 2,Nat.mod_add_div y 2⟩

def encoder (k : List Bool → Nat) (w : List Bool → List Column) (b : List Bool → Bool) :=
  Remote.encoder (fun t => program (k t) (w t)) (fun t => Pent.Adder.phase (b t))

theorem physical (k : List Bool → Nat) (w : List Bool → List Column) (b : List Bool → Bool)
    (t : List Bool) : (encoder k w b).row t=row (k t) (w t) (b t) :=
  Remote.encoded _ _ t

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote.Adder
