import Rule30.MiniStep

/-!
A finite program enters an infinite supply of records 11. Reaching
the end of the input only ends the choice of new commands.
-/
namespace Rule30.Diagonal.Packets.Mini
open Sections
open GrowingWord (one two three append put)

theorem extends_entry {n : Nat} {u v : Tape} (b d : Bool) (h : Same n u v) :
    Same (20+n) (entry b d u) (entry b d v) := by
  have g := append_same ((true,d)::driver) ((h.backward (sendKeys true)).decode (classify two))
  have e := append_same (op b true) (g.backward (warm b))
  rw [op_size,show ((true,d)::driver).length=13 by rfl,show 7+(13+n)=20+n by omega] at e
  exact e

def grow : Nat → Tape
  | 0 => fun _ => zero
  | k+1 => entry true true (grow k)

def fuel : Tape := fun i => grow (i+1) i

theorem consistent (k m : Nat) (le : k≤m) : Same (20*k) (grow k) (grow m) := by
  induction k generalizing m with
  | zero => intro j lt;omega
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [grow,grow,Nat.mul_succ,Nat.add_comm]
      exact extends_entry _ _ (ih _ (by omega))

theorem enough (k : Nat) : Same (20*k) (grow k) fuel := by
  intro j hi
  have a := consistent k (k+j+1) (by omega) j hi
  have b := consistent (j+1) (k+j+1) (by omega) j (by omega)
  exact a.trans b.symm

theorem renew : fuel = entry true true fuel := by
  funext j
  exact extends_entry true true (enough j) j (by omega)

def current (xs : Records) := xs.headD (true,true)

def cards : Records → Tape
  | [] => fuel
  | (b,d)::xs => entry b d (cards xs)

theorem unfold_cards (xs : Records) :
    cards xs = entry (current xs).1 (current xs).2 (cards xs.tail) := by
  cases xs with
  | nil => exact renew
  | cons a xs => rcases a with ⟨b,d⟩;rfl

def raw (xs : Records) (x : Bool) := append [two,three] (updateTail x (cards xs))
def initial (xs : Records) (x : Bool) := realize (raw xs x)
def row (xs : Records) (x : Bool) := run (initial xs x) 2

def eval (xs : Records) (x : Bool) : Nat → Bool
  | 0 => x
  | k+1 => result (eval xs x k) (current (xs.drop k)).1 (current (xs.drop k)).2

structure Point (u : Tape) (n : Nat) (xs : Records) (x : Bool) : Prop where
  active : Active u n
  tail : drop u n = updateTail x (cards xs)

variable {u : Tape} {n : Nat} {xs : Records} {x : Bool}

theorem Point.operation (h : Point u n xs x) :
    Live u n x (current xs).1 (current xs).2 (cards xs.tail) := by
  exact ⟨h.active,h.tail.trans (congrArg (updateTail x) (unfold_cards xs))⟩

theorem Point.here (h : Point u n xs x) : u n = (true,x) := h.operation.before.1

theorem Point.next (h : Point u n xs x) :
    Point (powers u 8) (n+20) xs.tail (result x (current xs).1 (current xs).2) :=
  ⟨h.operation.exit.1,h.operation.exit.2⟩

theorem blank (xs : Records) (x : Bool) : Blank (initial xs x) := realized_blank _

theorem drop_step (xs : Records) (k : Nat) : xs.drop (k+1) = (xs.drop k).tail := by
  rw [← List.drop_drop];cases xs.drop k <;> rfl

theorem orbit (xs : Records) (x : Bool) (k : Nat) :
    Point (pairAt (initial xs x) (8*k)) (2+20*k) (xs.drop k) (eval xs x k) := by
  induction k with
  | zero =>
    rw [initial,realize_all,List.drop_zero]
    have g : Guarded [two,three] := by unfold Guarded;decide
    exact ⟨(guarded _ _).mp g,funext (GrowingWord.beyond _ _)⟩
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,← Nat.add_assoc,eval,drop_step,Sweep.orbit (blank _ _)]
    exact ih.next

theorem at_row (xs : Records) (x : Bool) (k : Nat) :
    readAt (run (row xs x) (28*k)) (-2-12*k) =
      updateTail (eval xs x k) (cards (xs.drop k)) := by
  have e := (orbit xs x k).tail
  have t := funext (tailAt (initial xs x) (8*k) (2+20*k))
  rw [show 8*k+(2+20*k)=2+28*k by omega,
      show (↑(8*k:Nat):Int)-↑(2+20*k:Nat) = -2-12*k by omega,run_add] at t
  exact t.symm.trans e

theorem suffix (xs : Records) (x : Bool) (k : Nat) :
    readAt (run (row xs x) (28*k)) (-4-12*k) = inward (cards (xs.drop k)) := by
  have h := recover_read (run (row xs x) (28*k)) (-2-12*k) 1
  rw [show -2-12*(k:Int)-2*↑(1:Nat) = -4-12*k by omega] at h
  rw [← h,at_row,recover,recover,Supply.inward_update]

end Rule30.Diagonal.Packets.Mini
