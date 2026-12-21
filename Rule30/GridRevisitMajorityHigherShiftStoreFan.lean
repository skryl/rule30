import Rule30.GridRevisitMajorityHigherShiftStoreControl

/-!
A high last known cell makes the next cell independent of its
unobserved initial value. Iterate with any incoming stream, tracking
an expanding interval of fully determined cells on the east.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Fan
open Diagonal (Digit)
open Diagonal.Packets (readAt)
open LampStop.Borrow (Port Reads)
open Register (inject)
set_option maxHeartbeats 1200000
set_option Elab.async false

structure Data where
  width : Nat
  bits : Nat

def tick (r : Data) (q : Digit) : Data :=
  let z := inject r.bits q
  ⟨r.width+(z.testBit (r.width+1)).toNat,z ^^^ ((z >>> 1) ||| (z >>> 2))⟩
def feed (r : Data) (qs : List Digit) := qs.foldl tick r
def initial (b : Bool) : Data := ⟨2,2*b.toNat⟩
def Loaded (x : Row) (p : Int) (r : Data) :=
  ∀i : Nat,i<r.width → x (p+i)=r.bits.testBit i

variable {x : Row} {p : Int} {r : Data} {q : Digit} {b : Bool} {v : List Digit}

theorem beginAt (h : Port x p b v) : Loaded x p (initial b) := by
  have f : (x p,x (p+1))=(false,b) := by simpa [readAt,run] using h.live
  rw [Prod.mk.injEq] at f
  intro i l
  change i<2 at l
  rcases show i=0 ∨ i=1 by omega with rfl|rfl
  · cases b <;> simpa [initial] using f.1
  cases b <;> simpa [initial] using f.2

theorem pad (h : Loaded x p r) (e : (x (p-2),x (p-1))=q) (i : Nat) (l : i<r.width+2) :
    (inject r.bits q).testBit i=x (p-2+i) := by
  have small : q.1.toNat+2*q.2.toNat<2^2 := by
    cases q with | mk u v => cases u <;> cases v <;> decide
  rw [inject,Nat.testBit_or,Nat.testBit_shiftLeft]
  match i with
  | 0 =>
    rw [←e]
    simp [Nat.testBit_zero,Bool.toNat]
    cases x (p-2) <;> decide
  | 1 =>
    rw [←e,show p-2+↑(1:Nat)=p-1 by omega]
    simp
    cases x (p-2) <;> cases x (p-1) <;> decide
  | i+2 =>
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small
      (Nat.pow_le_pow_right (by decide) (by omega))),show p-2+↑(i+2:Nat)=p+i by omega]
    simp [show 2≤i+2 by omega,h i (by omega)]

theorem Loaded.next (h : Loaded x p r) (e : (x (p-2),x (p-1))=q) :
    Loaded (Rule30.step x) (p-1) (tick r q) := by
  intro i l
  let z := inject r.bits q
  change i<r.width+(z.testBit (r.width+1)).toNat at l
  have u : i≤r.width := by cases g : z.testBit (r.width+1) <;> rw [g] at l <;>
    simp [Bool.toNat] at l <;> omega
  have a := pad h e i (by omega)
  have m := pad h e (i+1) (by omega)
  have s : (z.testBit (i+1) || z.testBit (i+2))=(x (p-1+i) || x (p+i)) := by
    change z.testBit (i+1)=_ at m
    rw [show p-2+↑(i+1:Nat)=p-1+i by omega] at m
    by_cases g : i=r.width
    · subst i
      have d : z.testBit (r.width+1)=true := by
        cases k : z.testBit (r.width+1)
        · rw [k] at l;simp [Bool.toNat] at l
        rfl
      rw [←m,d];rfl
    have b := pad h e (i+2) (by omega)
    change z.testBit (i+2)=_ at b
    rw [m,b,show p-2+↑(i+2:Nat)=p+i by omega]
  simp only [Rule30.step,localRule,tick,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight]
  rw [a,Nat.add_comm 1 i,Nat.add_comm 2 i,s]
  congr 2 <;> first | omega | (congr 1 <;> omega)

theorem evolve (h : Loaded x p r) (a : Reads x (p-1) 0 v) :
    Loaded (run x v.length) (p-↑v.length) (feed r v) := by
  induction v generalizing x p r with
  | nil => simpa [feed,run] using h
  | cons q v ih =>
    have g : (x (p-2),x (p-1))=q := by
      simpa [readAt,run,show p-1-1=p-2 by omega] using a 0 (by simp)
    have b : Reads (run x 1) (p-1-1) 0 v := by
      intro i l
      rw [show p-1-1=p-1-↑(1:Nat) by omega,LampStop.Borrow.later,Nat.zero_add,Nat.add_comm,←Nat.zero_add (i+1),a _ (by simp;omega)]
      simp
    rw [List.length_cons,Nat.add_comm,run_add,show p-↑(1+v.length:Nat)=p-1-↑v.length by omega]
    exact ih (h.next g) b

theorem openPort (h : Port x p b v) :
    Loaded (run x v.length) (p-↑v.length) (feed (initial b) v) := evolve (beginAt h) h.data

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Fan
