import Rule30.CompassBellCrestRisePass

/-!
The comparison operands are the current binary digits of two
independent populations. Truncation after the length's highest
digit preserves every test, with zeros beyond the table.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Rise
open Pulse (Word)
open Dial (Stream Equal Live Fault test)

def operands (w : Word) (d : Nat) := ((w.count true).testBit d,(w.count false).testBit d)
def table (w : Word) : Stream :=
  List.ofFn (fun i : Fin (w.length.log2+1) => operands w i.val)

def balance (w : Word) (d : Nat) : Int :=
  (↑(w.count true / 2^d):Int)-↑(w.count false / 2^d)

theorem sizeTable (w : Word) : (table w).length=w.length.log2+1 := List.length_ofFn

theorem filled (w : Word) : table w≠[] := by
  have := sizeTable w
  intro e
  rw [e,List.length_nil] at this;omega

theorem tested (w : Word) (d : Nat) : test (table w) d=operands w d := by
  by_cases e : d<(table w).length
  · rw [test,List.getElem?_eq_getElem e,Option.getD_some]
    simp only [table,List.getElem_ofFn]
  have b : w.length<2^d := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (by rw [sizeTable] at e;omega))
  rw [test,List.getElem?_eq_none (by omega),operands,
    Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt List.count_le_length b),
    Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt List.count_le_length b)]
  rfl

theorem same (w : Word) (d : Nat) :
    Equal (table w) d ↔ balance w d%2=0 := by
  simp only [Equal,tested,operands,Nat.testBit_to_div_mod,balance]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  omega

theorem divided (w : Word) (d : Nat) (h : Equal (table w) d) :
    balance w d=2*balance w (d+1) := by
  rw [same,balance] at h
  rw [balance,balance,Nat.pow_succ,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul]
  omega

theorem remains (d : Nat) (z : Int) : (5^d*z)%2=z%2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show (5:Int)^(d+1)=5*5^d from Int.pow_succ' _ _,Int.mul_assoc]
    omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Rise
