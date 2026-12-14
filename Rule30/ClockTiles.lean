import Rule30.Plan.Packed
import Rule30.Front

/-!
An indefinitely repeating array of independent two-bit logic units.
The four physical input choices for each site are packed into a
hexadecimal digit with low-to-high lanes 00, 01, 10 and 11. Sites
increase from the least significant digit. Every digit in the initial
tile is a constant, a copy, or the complement of just one input.
-/
namespace Rule30.ClockTiles
open Plan.Packed

abbrev Input := Fin 4
abbrev Opcode := Fin 16

def tile : Nat := 0xccffcf3c30f3ff00c3c3c3cc3c33fc5c3c55c3cc33f3c33f3c3330cc0cf0f3ffcc333f0f0f00f0fff000f0000f00ffff0ffff0ff00f0f00f0f0055ff5fa5a0faff005a5a5a55a5aaf535a5335a55aafa5aafa5aaa05505f0faff55aaaf0f0f00f0fff000f0000f00ffff0ffff0ff00f0f00f0f00

/-- Little-endian truth tables. NAND is 7, AND is 8, NOR is 1. -/
def value (f : Opcode) (u : Input) := f.val.testBit u.val

def tap (op : Opcode) : Nat :=
  ([0,83,200,80,77,42,192,82,84,76,41,189,78,198,73,1] : List Nat)[op.val]!

private def digit (k : Nat) := (tile >>> (4*k)) &&& 15

theorem only_literals (k : Fin 232) :
    digit k.val = 0 ∨ digit k.val = 15 ∨ digit k.val = 3 ∨
      digit k.val = 12 ∨ digit k.val = 5 ∨ digit k.val = 10 := by
  decide +revert +kernel

theorem initial (k : Nat) (u : Input) :
    bit 4 tile k u.val = (digit k).testBit u.val := by
  have tail : (15:Nat).testBit u.val = true := by decide +revert
  simp [digit,bit,Nat.testBit_and,Nat.testBit_shiftRight,tail]

/-- Arbitrary input pairs in all lanes. This specifies a whole
ordinary binary row with no dependence on requested output gates. -/
def seed (u : Int → Input) : Row := fun j =>
  bit 4 tile (j%232).toNat (u (j/232)).val

def Carries (x : Row) (u : Int → Input) (d : Int) :=
  ∀ (i : Int) (k : Nat), k < 232 → x (d+232*i+k) = bit 4 tile k (u i).val

theorem init (u : Int → Input) : Carries (seed u) u 0 := by
  intro i k hk
  have lo : (0:Int) ≤ k := by omega
  have hi : (k:Int) < 232 := by omega
  simp only [seed,Int.zero_add,Int.add_comm (232*i) (↑k:Int),
    Int.add_mul_emod_self_left,Int.emod_eq_of_lt lo hi,Int.toNat_ofNat,
    Int.add_mul_ediv_left _ _ (by decide : (232:Int) ≠ 0),
    Int.ediv_eq_zero_of_lt lo hi]

private def evolve (r : Nat) : Nat → Nat
  | 0 => r
  | t+1 => update 4 (evolve r t)

private def sample := join 4 232 tile tile

/-- The leading 34 sites of the next unit close a 17-tick cone. -/
private theorem shared (u v : Input) (k : Fin 34) :
    bit 4 tile k.val u.val = bit 4 tile k.val v.val := by
  decide +revert +kernel

private theorem restore : (evolve sample 17 &&& ones (4*232)) = tile := by
  decide +kernel

private theorem outputs (f : Opcode) (u : Input) :
    bit 4 (evolve sample 6) (tap f) u.val = value f u := by
  decide +revert +kernel

theorem tap_bound (f : Opcode) : tap f < 232 := by decide +revert +kernel

variable {x : Row} {u : Int → Input} {d : Int}

private theorem Carries.cone (h : Carries x u d) (i : Int) (t k : Nat)
    (fit : k + 2*t < 266) :
    run x t (d+232*i+t+k) = bit 4 (evolve sample t) k (u i).val := by
  induction t generalizing k with
  | zero =>
    rw [run,evolve,Int.natCast_zero,Int.add_zero]
    by_cases low : k < 232
    · rw [h i k low,sample,join_left (u i).isLt low]
    · have high : 232 ≤ k := by omega
      rw [sample,join_right high,show d+232*i+↑k = d+232*(i+1)+↑(k-232:Nat) by omega,
        h (i+1) _ (by omega)]
      exact shared (u (i+1)) (u i) ⟨k-232,by omega⟩
  | succ t ih =>
    rw [run,step,evolve,update_bit,← ih k (by omega),← ih (k+1) (by omega),
      ← ih (k+2) (by omega)]
    congr 2 <;> omega

theorem Carries.next (h : Carries x u d) : Carries (run x 17) u (d+17) := by
  intro i k hk
  have lo : 4*k + (u i).val < 4*232 := by omega
  have eq := congrArg (fun z => bit 4 z k (u i).val) restore
  simp only [bit,Nat.testBit_and,ones_bit,decide_eq_true lo,Bool.and_true] at eq
  rw [show d+17+232*i+k = d+232*i+↑(17:Nat)+k by omega,h.cone i 17 k (by omega)]
  exact eq

theorem Carries.cycles (h : Carries x u d) (n : Nat) :
    Carries (run x (17*n)) u (d+17*n) := by
  induction n with
  | zero => simpa [run] using h
  | succ n ih =>
    rw [Nat.mul_succ,run_add,show d+17*↑(n+1) = d+17*n+17 by omega]
    exact ih.next

theorem Carries.read (h : Carries x u d) (n : Nat) (i : Int) (f : Opcode) :
    run x (17*n+6) (d+232*i+17*n+6+tap f) = value f (u i) := by
  rw [run_add,show d+232*i+17*n+6+tap f = (d+17*n)+232*i+↑(6:Nat)+tap f by omega,
    (h.cycles n).cone i 6 (tap f) (by have := tap_bound f; omega),outputs]

/-- At one tick of every 17-tick cycle the full array presents all
16 Boolean functions simultaneously, with independent inputs. -/
theorem parallel (u : Int → Input) (n : Nat) (i : Int) (f : Opcode) :
    run (seed u) (17*n+6) (232*i+17*n+6+tap f) = value f (u i) := by
  simpa only [Int.zero_add] using (init u).read n i f

/-- At the very next tick the adjacent NAND, NOR, AND outputs feed
one Rule 30 cell. The result is OR at the same moving offset as NAND. -/
theorem collision (u : Int → Input) (n : Nat) (i : Int) :
    run (seed u) (17*n+7) (232*i+17*n+7+82) = value 14 (u i) := by
  have table (v : Input) :
      localRule (value 7 v) (value 1 v) (value 8 v) = value 14 v := by
    decide +revert
  have h₀ := parallel u n i 7
  have h₁ := parallel u n i 1
  have h₂ := parallel u n i 8
  rw [show tap 7 = 82 by decide] at h₀
  rw [show tap 1 = 83 by decide] at h₁
  rw [show tap 8 = 84 by decide] at h₂
  rw [show 17*n+7 = 17*n+6+1 by omega,run,step,← table,← h₀,← h₁,← h₂]
  congr 2 <;> omega


/-- The whole physical row, including every argument copy and
every constant, recurs with this translation. -/
theorem restored (u : Int → Input) (n : Nat) (j : Int) :
    run (seed u) (17*n) (j+17*n) = seed u j := by
  let i := j/232
  let k := (j%232).toNat
  have hk : k < 232 := by unfold k; omega
  have site := ((init u).cycles n) i k hk
  rw [show 0+17*n+232*i+↑k = j+17*n by unfold i k; omega] at site
  exact site

/-- The NAND cell is causally active. Changing it while holding the
suffix on its right fixed changes the next collision result and every
later NAND reading on this ray. Changes to cells on the left are free. -/
theorem reused (u : Int → Input) (n : Nat) (i : Int) (y : Row)
    (h : Rightmost y (run (seed u) (17*n+6)) (232*i+17*n+6+82)) (m : Nat) :
    run y 1 (232*i+17*n+7+82) ≠ value 14 (u i) ∧
    run y (17*(m+1)) (232*i+17*(n+m+1)+6+82) ≠ value 7 (u i) := by
  constructor
  · have use := (h.after 1).1
    rw [← run_add,show 17*n+6+1 = 17*n+7 by omega,
      show 232*i+17*n+6+82+↑(1:Nat) = 232*i+17*n+7+82 by omega,collision] at use
    exact use
  · have use := (h.after (17*(m+1))).1
    have out := parallel u (n+m+1) i 7
    rw [show tap 7 = 82 by decide] at out
    rw [← run_add,show 17*n+6+17*(m+1) = 17*(n+m+1)+6 by omega,
      show 232*i+17*n+6+82+↑(17*(m+1):Nat) = 232*i+17*↑(n+m+1:Nat)+6+↑(82:Nat) by omega,
      out] at use
    simpa using use

end Rule30.ClockTiles
