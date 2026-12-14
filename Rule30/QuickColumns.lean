import Rule30.QuickDispatch
import Rule30.StripBits

/-!
An exact finite neighborhood check with a free suffix. Each packed
column contains all 8,192 assignments to thirteen independent bits.
One tick drops the last column, whose right neighbor is unknown.
-/
namespace Rule30.Quick.Columns
open StripBits

def fill (b : Bool) := if b then all else 0
def read (L : List Nat) (i : Nat) := L[i]?.getD 0

def Holds (x k : Nat) (L : List Nat) :=
  ∀ i, i<L.length → (read L i).testBit k=x.testBit i

def start (z : Nat) := List.ofFn fun j : Fin 21 =>
  if j.val<8 then fill (z.testBit j.val) else mask (j.val-8)

def lane (x : Nat) := (x >>> 8)%2^13

def tick (c : Nat) : List Nat → List Nat
  | a::b::xs => (c ^^^ (a ||| b)) :: tick a (b::xs)
  | _ => []

def write (v : Bool) : List Nat → List Nat
  | a::_::xs => a::fill v::xs
  | xs => xs

variable {x k : Nat} {L : List Nat}

set_option exponentiation.threshold 9000 in
theorem fill_bit (b : Bool) (h : k<2^13) : (fill b).testBit k=b := by
  cases b
  · exact Nat.zero_testBit _
  change all.testBit _=true
  rw [all,Nat.testBit_two_pow_sub_one,decide_eq_true (show k<8192 from h)]

theorem valid (x : Nat) : lane x<2^13 := Nat.mod_lt _ (by decide)

theorem load (z : Nat) (a : Agree x z 8) : Holds x (lane x) (start z) := by
  intro i hi
  have l : i<21 := by simpa [start] using hi
  rw [read,List.getElem?_eq_getElem hi]
  simp only [start,List.getElem_ofFn,Option.getD_some]
  split
  · next h => exact (fill_bit _ (valid x)).trans (a _ h).symm
  have eq : ∀ j : Fin 13, mask j.val=stripe j.val 13 := by decide +kernel
  have p := eq ⟨i-8,by omega⟩
  dsimp only at p
  rw [p,stripe_bit,decide_eq_true (valid x),Bool.true_and,lane,Nat.testBit_mod_two_pow,
    decide_eq_true (by omega : i-8<13),Bool.true_and,Nat.testBit_shiftRight,
    show 8+(i-8)=i by omega]

theorem Holds.value (h : Holds x k L) (u : k<2^13) {i : Nat} {b : Bool}
    (a : i<L.length) (e : read L i=fill b) : x.testBit i=b := by
  rw [←h _ a,e,fill_bit _ u]

theorem Holds.write (h : Holds x k L) (u : k<2^13) (v : Bool) :
    Holds (capture x v) k (Columns.write v L) := by
  intro i l
  rw [capture_bit]
  cases L with
  | nil => simp [Columns.write] at l
  | cons a L =>
    cases L with
    | nil =>
      have : i=0 := by simp [Columns.write] at l;omega
      subst i;exact h 0 (by simp)
    | cons b L =>
      simp [Columns.write] at l
      match i with
      | 0 => exact h 0 (by simp)
      | 1 => exact fill_bit v u
      | j+2 => exact h (j+2) (by simpa using l)

private theorem cell (c : Nat) (U : List Nat) (i : Nat) (l : i<(tick c U).length) :
    i+1<U.length ∧ read (tick c U) i=(read (c::U) i ^^^ (read U i ||| read U (i+1))) := by
  induction i generalizing c U with
  | zero =>
    match U with
    | [] => simp [tick] at l
    | [_] => simp [tick] at l
    | _::_::_ => exact ⟨by simp,rfl⟩
  | succ i ih =>
    match U with
    | [] => simp [tick] at l
    | [_] => simp [tick] at l
    | a::b::xs =>
      rw [tick,List.length_cons] at l
      obtain ⟨v,m⟩ := ih a (b::xs) (by omega)
      exact ⟨by simp only [List.length_cons];simp only [List.length_cons] at v;omega,m⟩

theorem Holds.tick (h : Holds x k L) (u : k<2^13) (c : Bool) :
    Holds (Watched.tick c x) k (Columns.tick (fill c) L) := by
  intro i l
  obtain ⟨v,p⟩ := cell _ _ _ l
  rw [p,Nat.testBit_xor,Nat.testBit_or,h i (by omega),h (i+1) v]
  cases i with
  | zero =>
    rw [Watched.tick_zero,show read (fill c::L) 0=fill c by rfl,fill_bit _ u]
    rfl
  | succ i =>
    rw [Watched.tick_next,show read (fill c::L) (i+1)=read L i by rfl,h i (by omega)]
    rfl

def sweep (L : List Nat) : Nat → List Nat
  | 0 => L
  | n+1 => tick (fill (clock n)) (sweep L n)

def half (L : List Nat) : Nat → List Nat
  | 0 => L
  | n+1 => tick (fill (clock (4+n))) (half L n)

theorem Holds.sweep (h : Holds x k L) (u : k<2^13) (d : Nat) :
    Holds (Quick.sweep x d) k (Columns.sweep L d) := by
  induction d with
  | zero => exact h
  | succ d ih => exact ih.tick u _

theorem Holds.half (h : Holds x k L) (u : k<2^13) (d : Nat) :
    Holds (Return.half x d) k (Columns.half L d) := by
  induction d with
  | zero => exact h
  | succ d ih => exact ih.tick u _

end Rule30.Quick.Columns
