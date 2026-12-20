import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioBranch

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A finite sequence of instructions runs on one untouched tape.
Each prefix ends with the live count and the entire next stock.
The idle program preserves the count and emits its zero flag forever.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Branch
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane

variable {N : Nat} {a : Op N} {v w : List (Op N)}

def pack : List (Op N) → Tape → Tape
  | [], s => s
  | a::v, s => a.stock (pack v s)

def legal : List (Op N) → Nat → Prop
  | [], _ => True
  | a::v, i => a.allowed i ∧ legal v (a.next i)

def result : List (Op N) → Nat → Nat
  | [], i => i
  | a::v, i => result v (a.next i)

theorem append (v w : List (Op N)) (s : Tape) : pack (v++w) s=pack v (pack w s) := by
  induction v <;> simp_all [pack]

theorem legal_append (v w : List (Op N)) (i : Nat) :
    legal (v++w) i ↔ legal v i ∧ legal w (result v i) := by
  induction v generalizing i <;> simp_all [legal,result,and_assoc]

theorem execute (hn : 2≤n) (h : Words.Stored x n i) (d : drop x n=pack v s) (l : legal v i) :
    Words.Stored (steps x (ticks N*v.length)) (n+cells N*v.length) (result v i) ∧
    drop (steps x (ticks N*v.length)) (n+cells N*v.length)=s := by
  induction v generalizing x n i with
  | nil => exact ⟨h,d⟩
  | cons a v ih =>
    obtain ⟨_,q,e⟩ := a.step hn h (show drop x n=a.stock (pack v s) from d) l.1
    rw [List.length_cons,Nat.mul_succ,Nat.mul_succ,Nat.add_comm _ (ticks N),
      Nat.add_comm _ (cells N),steps_add,←Nat.add_assoc]
    exact ih (by omega) q e l.2

theorem signal (hn : 2≤n) (h : Words.Stored x n i) (d : drop x n=pack (v++a::w) s)
    (l : legal (v++a::w) i) :
    steps x (ticks N*v.length+216) (n+cells N*v.length+278)=a.bit (result v i) := by
  rw [append] at d
  rw [legal_append] at l
  obtain ⟨h',d'⟩ := execute hn h d l.1
  rw [steps_add]
  exact (a.step (by omega) h' (show drop _ _=a.stock (pack w s) from d') l.2.1).1

theorem idle (hn : 2≤n) (h : Words.Stored x n i) (d : drop x n=Echo.stock) (k : Nat) :
    Words.Stored (steps x (408*k)) (n+632*k) i ∧
    drop (steps x (408*k)) (n+632*k)=Echo.stock ∧
    steps x (408*k+216) (n+632*k+278)=decide (i=0) := by
  induction k with
  | zero => exact ⟨h,d,(Words.zeroKeep hn h (d.trans Echo.Keep.loaded)).1⟩
  | succ k ih =>
    obtain ⟨_,q,e⟩ := Words.zeroKeep (by omega) ih.1 (ih.2.1.trans Echo.Keep.loaded)
    rw [Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc n,steps_add,steps_add _ (_+408),steps_add]
    exact ⟨q,e,(Words.zeroKeep (by omega) q (e.trans Echo.Keep.loaded)).1⟩

end Branch

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
