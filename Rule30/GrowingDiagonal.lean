import Rule30.GrowingWord
import Rule30.PeriodicCommands
import Rule30.DiagonalSweep

/-!
One finite patch for a growing word, between two fixed periodic
backgrounds in fixed phase. The clock and every digit are simply
coordinates in a single ordinary Rule 30 orbit.
-/
namespace Rule30.Diagonal.GrowingWord
open Carrier

/-- Read left from site zero: 00011001011110. -/
def base (j : Int) := (0x1e98 : Nat).testBit ((-j)%14).toNat

theorem spaced (t : Nat) (i j : Int) (eq : i%14 = j%14) :
    ray base t i = ray base t j := by
  induction t generalizing i j with
  | zero =>
    simp only [ray,run,Int.ofNat_zero,Int.sub_zero,base]
    congr 2 <;> omega
  | succ t ih =>
    rw [advance,advance]
    congr 1 <;> apply ih <;> omega

private theorem returns : ray base 7 = base := by
  have h (i : Fin 14) : ray base 7 i.val = base i.val := by
    decide +revert +kernel
  funext j
  let i : Fin 14 := ⟨(j%14).toNat, by omega⟩
  have eq : j%14 = (i.val:Int)%14 := by unfold i; simp only; omega
  rw [spaced _ j i.val eq,h]
  unfold base
  congr 2 <;> omega

def source : Commands.Stream where
  base := base
  width := 14
  period := 7
  positive := by decide
  phase := by decide
  spatial := by
    intro k
    unfold base
    congr 2 <;> omega
  cycle := returns
  sync := by decide +kernel

theorem source_label (t : Nat) : source.label t = stock t := by
  have lab (s : Fin 7) : source.label s.val = stock s.val := by
    decide +revert +kernel
  rw [Commands.Stream.label,source.reduce]
  exact (lab ⟨t%7,by omega⟩).trans (by simp [stock])

/-- A three separates the payload from zero padding. The final one
forces an active frontier independently of the payload. -/
def pad (w : List Digit) :=
  w ++ [three] ++ List.replicate (6-(w.length+1)%7) zero ++ [one]

def unpad (v : List Digit) := ((v.dropLast.reverse.dropWhile (· == zero)).tail).reverse

theorem unpad_pad (w : List Digit) : unpad (pad w) = w := by
  have strip (n : Nat) :
      (List.replicate n zero ++ three :: w.reverse).dropWhile (· == zero) =
      three :: w.reverse := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,List.cons_append,List.dropWhile_cons_of_pos (by rfl),ih]
  rw [unpad,pad,List.dropLast_concat,List.reverse_append,List.reverse_replicate,
    List.reverse_append]
  rw [show [three].reverse ++ w.reverse = three::w.reverse by rfl,strip,List.tail_cons,
    List.reverse_reverse]

theorem aligned (w : List Digit) : (pad w).length%7 = 0 := by
  simp only [pad,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

theorem capacity (w : List Digit) :
    w.length < (pad w).length ∧ (pad w).length ≤ w.length+8 := by
  simp only [pad,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

def bits : List Digit → List Bool
  | [] => []
  | (a,b)::xs => a :: b :: bits xs

def parse : List Bool → List Digit
  | [] => []
  | [a] => [(a,false)]
  | a::b::xs => (a,b) :: parse xs

theorem decode (w : List Digit) : parse (bits w) = w := by
  induction w with
  | nil => rfl
  | cons x xs ih => rw [bits,parse,ih]

def compile (u : List Bool) := pad (parse u)
def encoding := source.encoding compile
def seed (w : List Digit) := encoding.row (bits w)

theorem size (w : List Digit) :
    (encoding.data (bits w)).length ≤ 14*(w.length+8) := by
  rw [encoding,Commands.Stream.size,compile,decode]
  exact Nat.mul_le_mul_left 14 (capacity w).2

theorem blank (w : List Digit) : Blank (seed w) := source.right _ _

theorem loaded (w : List Digit) : pairAt (seed w) 0 = append (pad w) stock := by
  funext i
  have h := source.plays compile (bits w) i
  rw [compile,decode,source_label] at h
  have e : pairAt (seed w) 0 i = Commands.pair (ray (seed w) i) 0 := by
    simp [pairAt,Commands.pair]
  rw [e,seed,encoding,h]
  by_cases lt : i < (pad w).length
  · rw [List.getElem?_eq_getElem lt,inside _ _ _ lt];rfl
  · rw [List.getElem?_eq_none (by omega),Option.getD_none]
    rw [show i=(pad w).length+(i-(pad w).length) by omega,beyond]
    have eq := aligned w
    unfold stock
    rw [show ((pad w).length+(i-(pad w).length))%7=(i-(pad w).length)%7 by omega]

theorem physical (w : List Digit) (n : Nat) :
    pairAt (seed w) n = append (state (pad w) n) stock := by
  have h := Sweep.orbit (blank w) 0 n
  rw [Nat.zero_add,loaded,forever] at h
  exact h

theorem frontier (w : List Digit) (n : Nat) :
    let u := pairAt (seed w) (n+1)
    let b := (pad w).length+4*n+1
    u b = one ∧ u (b+7) = three ∧ ∀ i > b, u i = u (i+7) := by
  rw [physical,← forever]
  exact boundary (w:=pad w) (armed _) n

end Rule30.Diagonal.GrowingWord
