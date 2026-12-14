import Rule30.Clock

/-!
A binary counter of arbitrary precision at the left edge of the Rule 30
single-site seed. Tap i is complemented by a shift of 2^i ticks, which
preserves all earlier taps. This triangular structure lets us select
any desired word in one cycle.
-/
namespace Rule30.Counter
open Carrier Clock

def one (i : Int) := decide (i = 0)

theorem root : Root one := ⟨fun i h => by simp [one, show i ≠ 0 by omega], by decide⟩

/-- Pack all nonnegative coordinates of the moving frame in a natural number. -/
def orbit : Nat → Nat
  | 0 => 1
  | t+1 =>
    let x := orbit t
    (x <<< 2) ^^^ ((x <<< 1) ||| x)

def read (t k : Nat) := (orbit t).testBit k

theorem read_eq (t k : Nat) : read t k = ray one t k := by
  induction t generalizing k with
  | zero =>
    unfold read
    rw [orbit, show (1:Nat) = 2^0 by decide, Nat.testBit_two_pow]
    simp [one, ray, run, eq_comm]; omega
  | succ t ih =>
    have previous (d : Nat) : ((orbit t) <<< d).testBit k = ray one t ((k : Int)-d) := by
      rw [Nat.testBit_shiftLeft]
      by_cases h : d ≤ k
      · simpa [read, h, Int.ofNat_sub h] using ih (k-d)
      · simp [h, (root.after t).blank _ (show (k : Int)-d < 0 by omega)]
    rw [advance, localRule, ← ih, read, orbit, Nat.testBit_xor, Nat.testBit_or,
      previous, previous]
    rfl

def tap (i : Nat) := seek read (2^i) 0 (bound (2^i))

def ready (i : Nat) := (tap i-1)*2^i

theorem clock (i : Nat) : Tap one (2^i) (tap i) :=
  locate root (Nat.pow_pos (by decide)) read_eq 0 _ (Nat.zero_add _) (root.initial _)

theorem increasing {i j : Nat} (h : i < j) : tap i < tap j := by
  apply (clock i).before (clock j)
  rw [← Nat.mul_two, ← Nat.pow_succ]
  exact Nat.pow_dvd_pow 2 h

theorem ready_mono {i j : Nat} (h : i ≤ j) : ready i ≤ ready j := by
  have le : tap i ≤ tap j := by
    rcases Nat.eq_or_lt_of_le h with rfl|lt
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (increasing lt)
  exact Nat.mul_le_mul (Nat.sub_le_sub_right le 1) (Nat.pow_le_pow_right (by decide) h)

theorem flip (i t : Nat) (h : ready i ≤ t) :
    read (t+2^i) (tap i) = !read t (tap i) := by
  rw [read_eq, read_eq]
  exact (clock i).flip t h

theorem preserve {i j t : Nat} (h : i < j) (ht : ready j ≤ t) :
    read (t+2^j) (tap i) = read t (tap i) := by
  rw [read_eq, read_eq]
  exact ((clock j).prior.later ht) _ (by have := increasing h; omega)

/-- Set the low n bits of a phase by choosing one delay per input bit. -/
def dial (s : Nat) (w : List Bool) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let d := dial s w i
    if read (s+d) (tap i) = w[i]?.getD false then d else d+2^i

theorem dial_lt (s : Nat) (w : List Bool) (n : Nat) : dial s w n < 2^n := by
  induction n with
  | zero => simp [dial]
  | succ i ih =>
    rw [dial, Nat.pow_succ]
    split <;> omega

def start (n : Nat) := ready (n-1)

theorem dial_spec (w : List Bool) (n s : Nat) (hs : start n ≤ s)
    (i : Nat) (hi : i < n) :
    read (s + dial s w n) (tap i) = w[i]?.getD false := by
  induction n with
  | zero => omega
  | succ n ih =>
    have now : ready n ≤ s := hs
    rw [dial]
    by_cases e : i = n
    · subst i
      split
      · assumption
      · rename_i ne
        rw [← Nat.add_assoc, flip _ _ (by omega)]
        exact (show ∀ a b : Bool, a ≠ b → (!a) = b by decide) _ _ ne
    have smaller := ih (Nat.le_trans (ready_mono (Nat.sub_le n 1)) now) (by omega)
    split
    · exact smaller
    · rw [← Nat.add_assoc, preserve (show i < n by omega) (by omega), smaller]

theorem dial_unique (w : List Bool) (n s : Nat) (hs : start n ≤ s)
    (d : Nat) (hd : d < 2^n)
    (hits : ∀ i < n, read (s+d) (tap i) = w[i]?.getD false) :
    d = dial s w n := by
  induction n generalizing d with
  | zero => simp [dial] at hd ⊢; omega
  | succ n ih =>
    have now : ready n ≤ s := hs
    have prev : start n ≤ s := Nat.le_trans (ready_mono (Nat.sub_le n 1)) now
    have last := hits n (Nat.lt_succ_self _)
    rw [Nat.pow_succ] at hd
    rw [dial]
    by_cases lt : d < 2^n
    · have eq := ih prev d lt (fun i hi => hits i (by omega))
      rw [← eq, if_pos last]
    · let k := d-2^n
      have eq : k+2^n = d := by unfold k; omega
      have before (i : Nat) (hi : i < n) :
          read (s+k) (tap i) = w[i]?.getD false := by
        rw [← preserve hi (show ready n ≤ s+k by omega), Nat.add_assoc, eq]
        exact hits i (by omega)
      have chosen := ih prev k (by omega) before
      have ne : read (s+k) (tap n) ≠ w[n]?.getD false := by
        rw [← eq, ← Nat.add_assoc, flip n _ (by omega)] at last
        rw [← last]
        simp
      rw [← chosen, if_neg ne, eq]

def snapshot (t n : Nat) := List.ofFn fun k : Fin n => read t (tap k.val)

/-- Beginning at any sufficiently late tick, the next 2^n rows
display every n-bit vector exactly once at the designated taps. -/
theorem scan (w : List Bool) (s : Nat) (hs : start w.length ≤ s) :
    ∃ d < 2^w.length, snapshot (s+d) w.length = w ∧
      ∀ k < 2^w.length, snapshot (s+k) w.length = w → k = d := by
  refine ⟨dial s w w.length, dial_lt .., ?_, ?_⟩
  · apply List.ext_getElem
    · simp [snapshot]
    intro i hi hi'
    have hit := dial_spec w _ s hs i hi'
    simpa [snapshot, List.getElem?_eq_getElem hi'] using hit
  · intro k hk eq
    apply dial_unique w _ _ hs k hk
    intro i hi
    have hit := congrArg (fun a => a[i]?) eq
    simpa [snapshot, List.getElem?_eq_getElem, hi] using hit

end Rule30.Counter
