import Rule30.Plan.Packed
import Rule30.Simulation

/-!
A bit traveling to the left on a period-28 background and a NAND gate
with a persistent left-moving output. Unlike a translated finite defect,
this signal can leave an arbitrary wake to its right.
-/
namespace Rule30.Carrier

/-- Follow the site starting at j and moving one cell left per tick. -/
def ray (x : Row) (t : Nat) : Row := fun j => run x t (j-t)

theorem advance (x : Row) (t : Nat) (i : Int) :
    ray x (t+1) i = localRule (ray x t (i-2)) (ray x t (i-1)) (ray x t i) := by
  simp only [ray, run, step]
  congr 2 <;> omega

theorem add (x : Row) (s t : Nat) : ray x (s+t) = ray (ray x s) t := by
  induction t with
  | zero => funext i; simp [ray, run]
  | succ t ih =>
    funext i
    rw [← Nat.add_assoc, advance, ih, advance]

def Agree (i : Int) (x y : Row) := ∀ j ≤ i, x j = y j

variable {x y : Row} {i : Int}

theorem Agree.after (h : Agree i x y) (t : Nat) : Agree i (ray x t) (ray y t) := by
  induction t with
  | zero =>
    intro j hj
    simpa [ray, run] using h j hj
  | succ t ih =>
    intro j hj
    rw [advance, advance, ih _ (by omega), ih _ (by omega), ih _ hj]

/-- In increasing site order starting at 0, repeat 0111111001001101101000110000. -/
def background (j : Int) := (0xc5b27e : Nat).testBit (j%28).toNat

theorem periodic (t : Nat) (i j : Int) (eq : i%28 = j%28) :
    ray background t i = ray background t j := by
  induction t generalizing i j with
  | zero => simp [ray, run, background, eq]
  | succ t ih =>
    rw [advance, advance]
    congr 1 <;> apply ih <;> omega

theorem cycle : ray background 4 = background := by
  have table (s : Fin 28) : ray background 4 s.val = background s.val := by
    decide +revert +kernel
  funext j
  let s : Fin 28 := ⟨(j%28).toNat, by omega⟩
  have eq : j%28 = (s.val : Int)%28 := by change j%28 = (↑(j%28).toNat : Int)%28; omega
  rw [periodic 4 j s.val eq, table]
  unfold background
  rw [eq]

/-- A zero on diagonal 0 isolates the following diagonal from erasure. -/
theorem zero (t : Nat) : ray background t 0 = false := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases small : t < 4
    · rcases show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega with rfl | rfl | rfl | rfl <;> decide
    · rw [show t = 4+(t-4) by omega, add, cycle, ih (t-4) (by omega)]

/-- A bit at 1 is retained relative to the carrier at every tick.
All sites strictly to its right are arbitrary. -/
theorem signal (h : Agree 0 x background) (t : Nat) :
    (ray x t 1 ^^ ray background t 1) = (x 1 ^^ background 1) := by
  induction t with
  | zero => simp [ray, run]
  | succ t ih =>
    rw [advance, advance, h.after t (1-2) (by decide), h.after t (1-1) (by decide),
        show (1:Int)-1 = 0 by decide, zero]
    simpa [localRule, Bool.xor_assoc, Bool.xor_left_comm] using ih

theorem send (h : Agree 0 x background) (n : Nat) : run x (4*n) (1-4*n) = x 1 := by
  have eq (k : Nat) : ray background (4*k) = background := by
    induction k with
    | zero => funext i; simp [ray, run]
    | succ k ih => rw [Nat.mul_succ, add, ih, cycle]
  have result := signal h (4*n)
  rw [eq, Bool.xor_left_inj] at result
  simpa [ray] using result

def input (a b : Bool) : Row := fun j =>
  if j = 1 then a else if j = 8 then b else background j

/-- A gate requires just the carrier to the left and the six fixed sites
between inputs. The rest of the right half-line is free. -/
def Gate (x : Row) (a b : Bool) := Agree 8 x (input a b)

private theorem field (a b : Bool) (t : Nat) :
    Agree 0 (ray (input a b) t) (ray background t) := by
  apply Agree.after
  intro j hj
  simp [input, show j ≠ 1 by omega, show j ≠ 8 by omega]

/-- Finite light cone in the moving frame, packed from right to left. -/
def evolve (r : Nat) : Nat → Nat
  | 0 => r
  | t+1 => evolve ((r >>> 2) ^^^ ((r >>> 1) ||| r)) t

theorem evolve_sound (x : Row) (j : Int) (r t : Nat)
    (h : ∀ k ≤ 2*t, r.testBit k = x (j-k)) :
    (evolve r t).testBit 0 = ray x t j := by
  induction t generalizing x r with
  | zero => simpa [evolve, ray, run] using h 0 (by omega)
  | succ t ih =>
    rw [evolve, Nat.add_comm t 1, add]
    apply ih
    intro k hk
    rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
        h _ (by omega), h _ (by omega), h _ (by omega), advance]
    simp only [ray, run, Int.ofNat_zero, Int.sub_zero, localRule]
    congr 2 <;> first | omega | (congr 1 <;> omega)

def sample (x : Row) (t : Nat) (j : Int) :=
  (evolve (Plan.Packed.pack (fun k => x (j-k)) (2*t+1)) t).testBit 0

theorem sample_eq (x : Row) (t : Nat) (j : Int) : sample x t j = ray x t j := by
  apply evolve_sound
  intro k hk
  simp [Plan.Packed.pack_bit, show k < 2*t+1 by omega]

private theorem repeat_gate (a b : Bool) :
    Agree 8 (ray (input a b) 13) (ray (input a b) 9) := by
  intro j hj
  by_cases le : j ≤ 0
  · rw [field a b _ _ le, field a b _ _ le,
        show 13 = 4+9 by decide, add, cycle]
  have table (u v : Bool) (k : Fin 8) :
      sample (input u v) 13 (k.val+1) = sample (input u v) 9 (k.val+1) := by
    decide +revert +kernel
  have h := table a b ⟨(j-1).toNat, by omega⟩
  change sample (input a b) 13 (↑(j-1).toNat+1) = sample (input a b) 9 (↑(j-1).toNat+1) at h
  rwa [show (↑(j-1).toNat:Int)+1 = j by omega, sample_eq, sample_eq] at h

private theorem loop (a b : Bool) (t : Nat) (ht : 9 ≤ t) :
    ray (input a b) (t+4) 8 = ray (input a b) t 8 := by
  have eq := (repeat_gate a b).after (t-9) 8 (by decide)
  rwa [← add, ← add, show 13+(t-9) = t+4 by omega, show 9+(t-9) = t by omega] at eq

variable {a b : Bool}

theorem Gate.and (h : Gate x a b) : run x 4 4 = (a && b) := by
  have table (u v : Bool) : sample (input u v) 4 8 = (u && v) := by decide +revert +kernel
  exact ((Agree.after h 4) 8 (by decide)).trans ((sample_eq _ _ _).symm.trans (table a b))

private theorem nand_table (a b : Bool) (n : Nat) :
    ray (input a b) (7+4*n) 8 = !(a && b) := by
  have table (u v : Bool) : sample (input u v) 7 8 = !(u && v) ∧
      sample (input u v) 11 8 = !(u && v) := by decide +revert +kernel
  induction n with
  | zero => exact (sample_eq _ _ _).symm.trans (table a b).1
  | succ n ih =>
    by_cases e : n = 0
    · subst n
      exact (sample_eq _ _ _).symm.trans (table a b).2
    rw [show 7+4*(n+1) = 7+4*n+4 by omega, loop a b _ (by omega), ih]

/-- The same physical NAND output remains readable every four ticks
as it moves left. Sites beyond the second input cannot disturb it. -/
theorem Gate.nand (h : Gate x a b) (n : Nat) :
    run x (7+4*n) (1-4*n) = !(a && b) := by
  have hit := ((Agree.after h (7+4*n)) 8 (by decide)).trans (nand_table a b n)
  unfold ray at hit
  rwa [show (8:Int)- ↑(7+4*n) = 1-4*n by omega] at hit

/-- With the first slot high, the second slot is a persistent bit. -/
theorem Gate.buffer (h : Gate x true b) (n : Nat) : ray x (4*n) 8 = b := by
  have rep : Agree 8 (ray (input true b) 4) (input true b) := by
    intro j hj
    by_cases le : j ≤ 0
    · rw [field _ _ _ _ le, cycle, input, if_neg (by omega), if_neg (by omega)]
    have table (v : Bool) (k : Fin 8) :
        sample (input true v) 4 (k.val+1) = input true v (k.val+1) := by
      decide +revert +kernel
    have eq := table b ⟨(j-1).toNat, by omega⟩
    change sample (input true b) 4 (↑(j-1).toNat+1) = input true b (↑(j-1).toNat+1) at eq
    rwa [show (↑(j-1).toNat:Int)+1 = j by omega, sample_eq] at eq
  have same : Gate (ray x (4*n)) true b := by
    induction n with
    | zero => rwa [Nat.mul_zero, show ray x 0 = x by funext i; simp [ray, run]]
    | succ n ih =>
      rw [Nat.mul_succ, add]
      exact fun j hj => ((Agree.after ih 4) j hj).trans (rep j hj)
  exact same 8 (by decide)

/-- Two input cells on a fixed periodic left tail and a zero right tail. -/
def encoding : Encoding where
  start _ := 0
  data w := List.ofFn fun k : Fin 9 =>
    input (w[0]?.getD false) (w[1]?.getD false) k.val
  left := ⟨List.ofFn fun k : Fin 28 => background (-1-k.val), by simp⟩
  right := ⟨[false], by decide⟩

theorem prepared (a b : Bool) : Gate (encoding.row [a,b]) a b := by
  intro j hj
  simp only [Encoding.row, encoding, List.length_ofFn, List.get_eq_getElem, List.getElem_ofFn,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  split
  · rename_i h
    simp only [Period.read, List.length_ofFn, List.get_eq_getElem, List.getElem_ofFn]
    rw [input, if_neg (by omega), if_neg (by omega)]
    unfold background
    congr 2 <;> omega
  · rw [dif_pos (by omega), show (↑(j-0).toNat : Int) = j by omega]

end Rule30.Carrier
