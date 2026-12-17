import Rule30.PentaTollSwiftWakeFullPhysical

/-!
Two unsigned two-bit operands 2A+D and 2B+E. The twelve initial
cells, in increasing spatial order, are 1 a A B a 1 1 d e 0 e 1.
Lowercase denotes a complemented literal. No output or carry is
inserted. This file gives a packed model of the fourteen cells
through lag thirteen behind the right edge, with an exact proof
against the raw Rule 30 orbit.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Binary
open Cascade Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 1800000

def literal (a b d e : Bool) (i : Nat) :=
  if i=0 ∨ i=5 ∨ i=6 ∨ i=11 then true
  else if i=1 ∨ i=4 then !a
  else if i=2 then a
  else if i=3 then b
  else if i=7 then !d
  else if i=8 ∨ i=10 then !e else false

def seed (a b d e : Bool) : Row := fun j =>
  if 0≤j ∧ j≤11 then literal a b d e j.toNat else false

def code (a b d e : Bool) := pack (fun j => literal a b d e (11-j)) 12
def update (x : Nat) := (x ^^^ ((x <<< 1) ||| (x <<< 2))) % 2^14
def advance (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => update (advance x n)

def Tracks (x : Row) (i : Int) (z : Nat) :=
  Clear x i ∧ ∀ j : Nat,j<14 → z.testBit j=x (i-↑j)

variable {x : Row} {i : Int} {z : Nat}

theorem clear (a b d e : Bool) : Clear (seed a b d e) 11 := by
  intro j h
  rw [seed,if_neg (by omega)]

theorem beginning (a b d e : Bool) :
    Tracks (seed a b d e) 11 (code a b d e) := by
  refine ⟨clear _ _ _ _,?_⟩
  intro j h
  rw [code,pack_bit,seed]
  split
  · rw [decide_eq_true (by omega : j<12),Bool.true_and,
      show (11-(↑j:Int)).toNat=11-j by omega]
  rw [decide_eq_false (by omega : ¬j<12)]
  rfl

theorem Tracks.next (h : Tracks x i z) : Tracks (run x 1) (i+1) (update z) := by
  refine ⟨Stream.clearAfter h.1 1,?_⟩
  intro j l
  have e (d : Nat) : (z <<< d).testBit j=x (i-↑j+↑d) := by
    rw [Nat.testBit_shiftLeft]
    by_cases a : d≤j
    · simp [a,h.2 _ (show j-d<14 by omega),show i-↑(j-d:Nat)=i-↑j+↑d by omega]
    simp [a,h.1 _ (show i<i-↑j+↑d by omega)]
  rw [update,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,Nat.testBit_xor,
    Nat.testBit_or,e,e,h.2 j l,show i+1-↑j=i-↑j+1 by omega,Stream.sent]
  rfl

theorem Tracks.later (h : Tracks x i z) (t : Nat) :
    Tracks (run x t) (i+↑t) (advance z t) := by
  induction t with
  | zero => simpa [advance,run] using h
  | succ t ih =>
    rw [run_add,advance,Int.natCast_succ,←Int.add_assoc]
    exact ih.next

theorem physical (a b d e : Bool) (t : Nat) :
    Tracks (run (seed a b d e) t) (11+↑t) (advance (code a b d e) t) :=
  (beginning a b d e).later t

theorem add (x n t : Nat) : advance x (n+t)=advance (advance x n) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [←Nat.add_assoc,advance,advance,ih]

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Binary
