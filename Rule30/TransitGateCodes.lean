import Rule30.TransitFullGate
import Rule30.TransitSignature
import Rule30.StripBits

/-!
A bijective bit encoding of the admissible toggles at a single
target. The last input splits a test into an arbitrary table on
the earlier inputs and a smaller admissible coefficient.
-/
namespace Rule30.Controlled.Exact.Codes
open Arithmetic StripBits

def shift (n : Nat) (a : Tape) : Tape := fun i => a (n+i)
def join (n : Nat) (a b : Tape) : Tape := fun i => if i<n then a i else b (i-n)

theorem head (n : Nat) (a b : Tape) : Agree n (join n a b) a :=
  fun _ hi => if_pos hi

theorem tail (n : Nat) (a b : Tape) : shift n (join n a b) = b := by
  funext i
  simp [shift,join,show ¬n+i<n by omega,show n+i-n=i by omega]

theorem split {n m : Nat} {a b : Tape} :
    Agree (n+m) a b ↔ Agree n a b ∧ Agree m (shift n a) (shift n b) := by
  constructor
  · intro e
    exact ⟨fun _ hi => e _ (by omega),fun i hi => e (n+i) (by omega)⟩
  rintro ⟨lo,hi⟩ i lt
  by_cases l : i < n
  · exact lo _ l
  have q := hi (i-n) (by omega)
  simpa only [shift,Nat.add_sub_of_le (Nat.le_of_not_gt l)] using q

theorem numeric {n : Nat} {a b : Tape} :
    number a n = number b n ↔ Agree n a b := by
  constructor
  · intro h i hi
    rw [← label a _ _ hi,← label b _ _ hi,h]
  intro e
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [number,number,e n (by omega),ih (fun _ h => e _ (by omega))]

theorem representative {j n : Nat} (lt : j < 2^n) : number j.testBit n = j := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases p : i < n
  · exact label _ _ _ p
  have t := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt p)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (small _ _) t),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt t)]

def table (n : Nat) (a : Tape) : Test := fun x => a (number x n)

theorem table_small (n : Nat) (a : Tape) : Small n (table n a) :=
  fun _ _ e => congrArg a (numeric.mpr e)

theorem table_eq {n : Nat} {a b : Tape} :
    table n a = table n b ↔ Agree (2^n) a b := by
  constructor
  · intro e i hi
    have z := congrFun e i.testBit
    simpa only [table,representative hi] using z
  intro e
  funext x
  exact e _ (small x n)

theorem table_all {n : Nat} {f : Test} (h : Small n f) : ∃ a, table n a = f := by
  refine ⟨fun j => f j.testBit,?_⟩
  funext x
  exact h _ _ (label x n)

def width : Nat → Nat
  | 0 => 1
  | 1 => 2
  | n+2 => 2^(n+1) + width n

def decode : Nat → Tape → Test
  | 0, a => table 0 a
  | 1, a => table 1 a
  | n+2, a => plus (table (n+1) a)
      (times (bit (n+1)) (decode n (shift (2^(n+1)) a)))

theorem plus_empty (f : Test) : plus (fun _ => false) f = f := by funext x;simp [plus]

theorem legal (n : Nat) (a : Tape) : Admissible n (decode n a) := by
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    match n with
    | 0 => exact table_small _ _
    | 1 => exact table_small _ _
    | n+2 =>
      have d := ih n (by omega) (shift (2^(n+1)) a)
      rw [decode]
      refine ⟨small_plus ((table_small _ _).mono (by omega)) d.top.small,?_⟩
      rw [delta_plus,delta_zero (table_small _ _),coefficient (d.small.mono (by omega))]
      simpa [plus_empty] using d

theorem unique {n : Nat} {a b : Tape} :
    decode n a = decode n b ↔ Agree (width n) a b := by
  induction n using Nat.strongRecOn generalizing a b with
  | ind n ih =>
    match n with
    | 0 => exact table_eq (n:=0)
    | 1 => exact table_eq (n:=1)
    | n+2 =>
      rw [width,split,← table_eq,← ih n (by omega),decode,decode]
      constructor
      · intro e
        have z := congrArg (delta (n+1)) e
        rw [delta_plus,delta_plus,delta_zero (table_small _ _),delta_zero (table_small _ _),
          coefficient ((legal n _).small.mono (by omega)),
          coefficient ((legal n _).small.mono (by omega))] at z
        have d : decode n (shift (2^(n+1)) a) = decode n (shift (2^(n+1)) b) := by
          simpa [plus_empty] using z
        rw [d] at e
        refine ⟨?_,d⟩
        funext x
        exact (show ∀ a b c : Bool, (a ^^ c) = (b ^^ c) → a=b by decide) _ _ _ (congrFun e x)
      rintro ⟨u,v⟩
      rw [u,v]

theorem onto {n : Nat} {f : Test} (h : Admissible n f) : ∃ a, decode n a = f := by
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih =>
    match n with
    | 0 => exact table_all h.small
    | 1 => exact table_all h.small
    | n+2 =>
      obtain ⟨a,u⟩ := table_all (basePart_small h.small)
      obtain ⟨b,v⟩ := ih n (by omega) h.2
      refine ⟨join (2^(n+1)) a b,?_⟩
      rw [decode,tail,v,table_eq.mpr (head _ _ _),u]
      funext x
      simp [basePart,plus,Bool.xor_assoc]

end Rule30.Controlled.Exact.Codes
