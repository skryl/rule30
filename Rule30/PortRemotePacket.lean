import Rule30.Packet

/-!
The left end of a finite packet travels through a blank interval.
The right continuation is unrestricted.
-/
namespace Rule30.PortWrite.Remote.Wave
open Packet

def advance (width x : Nat) :=
  ((x <<< 2) ^^^ (x ||| (x <<< 1))) % 2^width

def incoming (width x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => incoming width (advance width x) t

theorem incoming_add (width x t u : Nat) :
    incoming width x (t+u) = incoming width (incoming width x t) u := by
  induction t generalizing x with
  | zero => simp [incoming]
  | succ t ih => rw [Nat.succ_add, incoming, incoming, ih]

/-- A left-moving packet preceded by at least 2g zeros. -/
structure Front (width : Nat) (x : Row) (p : Int) (g w : Nat) : Prop where
  gap : ∀ i : Int, p-2*g ≤ i → i<p → x i=false
  word : Has x p width w

variable {x : Row} {width : Nat} {p : Int} {g w : Nat}

theorem Front.next (h : Front width x p (g+1) w) :
    Front width (step x) (p-1) g (advance width w) := by
  constructor
  · intro i lo hi
    rw [step,h.gap _ (by omega) (by omega),h.gap _ (by omega) (by omega),
        h.gap _ (by omega) (by omega)]
    rfl
  intro i hi
  simp only [advance,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,
             Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft,step,localRule]
  match i with
  | 0 =>
    simp only [show (0:Nat)<1 by decide,show (0:Nat)<2 by decide,
               show ¬(1:Nat)≤0 by decide,show ¬(2:Nat)≤0 by decide,
               decide_false,Bool.false_and]
    rw [h.word 0 (by omega), h.gap (p-1+↑(0:Nat)-1) (by omega) (by omega),
        h.gap (p-1+↑(0:Nat)) (by omega) (by omega)]
    simp
  | 1 =>
    simp only [show ¬(2:Nat)≤1 by decide,decide_false,Bool.false_and,
               decide_eq_true (Nat.le_refl 1),Bool.true_and]
    rw [h.word 1 (by omega), h.word (1-1) (by omega),
        h.gap (p-1+↑(1:Nat)-1) (by omega) (by omega)]
    rw [Bool.or_comm]
    congr 3 <;> omega
  | i+2 =>
    rw [decide_eq_true (by omega : 2≤i+2), Bool.true_and,
        decide_eq_true (by omega : 1≤i+2), Bool.true_and,
        h.word _ (by omega),h.word _ (by omega),h.word _ (by omega),Bool.or_comm]
    congr 2 <;> first | omega | (congr 1 <;> omega)

theorem Front.after (h : Front width x p g w) (t : Nat) (ht : t≤g) :
    Front width (run x t) (p-t) (g-t) (incoming width w t) := by
  induction t generalizing x p g w with
  | zero => simpa [run,incoming] using h
  | succ t ih =>
    cases g with
    | zero => omega
    | succ g =>
      rw [incoming,show t+1=1+t by omega,run_add,
          show p-↑(1+t:Nat)=p-1-t by omega,
          show g+1-(1+t)=g-t by omega]
      exact ih h.next (by omega)

theorem incoming_head (w t : Nat) (pos : 0<width) :
    (incoming width w t).testBit 0=w.testBit 0 := by
  induction t generalizing w with
  | zero => rfl
  | succ t ih =>
    rw [incoming,ih]
    simp [advance,pos,Nat.testBit_mod_two_pow,Nat.testBit_xor,Nat.testBit_or,
          Nat.testBit_shiftLeft]

end Rule30.PortWrite.Remote.Wave
