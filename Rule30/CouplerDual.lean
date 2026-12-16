import Rule30.CouplerCompactResult

/-! Read a vertical pair of neighboring columns as a ternary stream.
Its western neighbor is a one-sided cellular automaton on the stream. -/
namespace Rule30.Coupler.Wicket.Dual
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x : Row} {a : Int} {t n m k : Nat}

abbrev Digit := Fin 3
abbrev Tape := Nat → Digit

def letter (b c : Bool) : Digit := if b then 0 else if c then 1 else 2
def cell (u : Digit) := decide (u.val=0)
def either (u : Digit) := decide (u.val≠2)
def combine (u v : Digit) := letter (cell v ^^ either u) (cell u)
def pass (s : Tape) : Tape := fun t => combine (s t) (s (t+1))
def layers (s : Tape) : Nat → Tape
  | 0 => s
  | n+1 => pass (layers s n)

def trace (x : Row) (a : Int) : Tape := fun t =>
  letter (run x t a) (run x t (a+1))

theorem laws : (∀u v : Digit,letter (cell (combine u v)) (cell u)=combine u v) ∧
    (∀u v r : Digit,localRule (cell (combine (combine u v) r))
      (cell (combine u v)) (cell u)=cell r) := by decide +kernel

theorem western (x : Row) (a : Int) : pass (trace x (a+1))=trace x a := by
  funext t
  rw [pass,trace,trace,trace,run,step,Int.add_sub_cancel]
  exact (show ∀b c d e : Bool,
    combine (letter c d) (letter (localRule b c d) e)=letter b c
      by decide +kernel) _ _ _ _

theorem natural (x : Row) (a : Int) (n : Nat) :
    layers (trace x (a+↑n)) n=trace x a := by
  induction n generalizing a with
  | zero => simp [layers]
  | succ n ih =>
    rw [show a+↑(n+1:Nat)=a+1+↑n by omega,layers,ih,western]

def target : Tape := fun t => letter ((0xd4:Nat).testBit (t%11)) ((0x747:Nat).testBit (t%11))

def Triangle (n : Nat) (s : Tape) := ∀t<n,layers s n t=target t

def Deep := ∀n,∃s,Triangle n s

theorem localTest (s v : Tape) (e : ∀k≤t+n,s k=v k) : layers s n t=layers v n t := by
  induction n generalizing t with
  | zero => exact e _ (by omega)
  | succ n ih =>
    rw [layers,layers,pass,pass,ih (t:=t) (fun j l => e j (by omega)),
      ih (t:=t+1) (fun j l => e j (by omega))]

theorem finiteTest (s v : Tape) (e : ∀k<2*n,s k=v k) (h : Triangle n s) :
    Triangle n v := fun i l =>
  (localTest v s (n:=n) (t:=i) (fun j r => (e j (by omega)).symm)).trans (h i l)

theorem rim (t : Nat) :
    (bit (2+39*↑t-1)=true ∨ cell (target t)=bit (2+39*↑t)) ∧
    cell (combine (target t) (target (t+1)))=bit (2+39*↑t-1) := by
  let k : Fin 11 := ⟨t%11,by omega⟩
  have r : ∀j : Fin 11,
      (bit (2+39*(j.val:Int)-1)=true ∨ cell (target j.val)=bit (2+39*(j.val:Int))) ∧
      cell (combine (target j.val) (target (j.val+1)))=bit (2+39*(j.val:Int)-1)
      := by decide +kernel
  have u : k.val=t%11 := rfl
  have q : target t=target k.val := by simp [target,u]
  have p : target (t+1)=target (k.val+1) := by
    rw [target,target,show (t+1)%11=(k.val+1)%11 by omega]
  rw [same (i:=2+39*↑t-1) (j:=2+39*(k.val:Int)-1) (by omega),
    same (i:=2+39*↑t) (j:=2+39*(k.val:Int)) (by omega),q,p]
  exact r k

end Rule30.Coupler.Wicket.Dual
