import Rule30.QuickLibraryPulseTrace

/-!
Prefix propagation with a variable loss of one or two sites per tick.
Every successful trace certifies both a final word and the exact
two boundary rays at each earlier tick, for arbitrary continuation.
-/
namespace Rule30.Quick.Seven.Library.Braid.Trace
open Packet Plan.Packed

def window (x : Row) (j : Int) (w : Nat) :=
  pack (fun i => x (j+↑i)) w

variable {x : Row} {j : Int} {w n m z k loss out : Nat} {xs : List Nat}

theorem real (x : Row) (j : Int) (w : Nat) : Has x j w (window x j w) := by
  intro i hi
  simp [window,pack_bit,hi]

theorem crop (h : Has x j w z) (le : m≤w) : window x j m=z%2^m := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases a : i<m
  · simp [window,pack_bit,Nat.testBit_mod_two_pow,a,h i (by omega)]
  simp [window,pack_bit,Nat.testBit_mod_two_pow,a]

theorem read (h : Has x j w z) (le : m≤w) (eq : z%2^m=out) : Has x j m out := by
  rw [←eq,←crop h le]
  exact real _ _ _

def next (fast : Bool) (w : Nat) (xs : List Nat) :=
  if fast then xs.map (fun z => update 1 z % 2^(w-2))
  else Pulse.Trace.branch w xs

def width (fast : Bool) (w : Nat) := if fast then w-2 else w-1

theorem propagate (h : window x j w ∈ xs) (ok : 2≤w) (fast : Bool) :
    window (step x) (j+1) (width fast w) ∈ next fast w xs := by
  cases fast
  · have a : window x j (w+1) % 2^w ∈ xs := by
      rwa [←crop (real x j (w+1)) (Nat.le_succ w)]
    have b := crop ((real x j (w+1)).after 1 (m:=w-1) (by omega)) (Nat.le_refl _)
    change window (step x) (j+1) (w-1) ∈ Pulse.Trace.branch w xs
    change window (step x) (j+1) (w-1)=update 1 (window x j (w+1)) % 2^(w-1) at b
    rw [b]
    exact Pulse.Trace.extend a
  · have b := crop ((real x j w).after 1 (m:=w-2) (by omega)) (Nat.le_refl _)
    exact List.mem_map.mpr ⟨_,h,b.symm⟩

def accepts (guard : Nat → Nat) (out m loss k w : Nat) (xs : List Nat) : Nat → Bool
  | 0 => decide (m≤w) && xs.all (fun z => z % 2^m == out)
  | n+1 =>
    let fast := loss.testBit k
    (decide (2≤w) && xs.all (fun z => z%4 == guard k)) &&
    accepts guard out m loss (k+1) (width fast w) (next fast w xs) n

theorem sound {guard : Nat → Nat} (h : window x j w ∈ xs)
    (ok : accepts guard out m loss k w xs n=true) :
    Has (run x n) (j+↑n) m out ∧
      ∀ t<n, Has (run x t) (j+↑t) 2 (guard (k+t)) := by
  induction n generalizing x j k w xs with
  | zero =>
    rw [accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
    simp only [run,Int.natCast_zero,Int.add_zero]
    refine ⟨?_,fun _ ht => by omega⟩
    exact read (real x j w) ok.1 (beq_iff_eq.mp (List.all_eq_true.mp ok.2 _ h))
  | succ n ih =>
    rw [accepts,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    have a := ih (propagate h ok.1.1 _) ok.2
    constructor
    · rw [show n+1=1+n by omega,run_add,show j+↑(1+n:Nat)=j+1+↑n by omega]
      exact a.1
    intro t ht
    cases t with
    | zero =>
      simp only [run,Int.natCast_zero,Int.add_zero,Nat.add_zero]
      exact read (real x j w) ok.1.1 (beq_iff_eq.mp (List.all_eq_true.mp ok.1.2 _ h))
    | succ t =>
      rw [show t+1=1+t by omega,run_add,show j+↑(1+t:Nat)=j+1+↑t by omega,
        show k+(1+t)=k+1+t by omega]
      exact a.2 _ (by omega)

end Rule30.Quick.Seven.Library.Braid.Trace
