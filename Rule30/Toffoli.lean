import Rule30.Basic

/-! A reversible controlled-controlled-NOT on independent physical
cells. Observe the data at speed one to the right. -/
namespace Rule30.Toffoli

private theorem table (a b c d e : Bool) :
    localRule (localRule a b c) (localRule b c d) (localRule c d e) =
      (a ^^ ((b == c) && (d || e))) := by decide +revert

/-- A two-tick normal form valid on the whole line. -/
theorem twice (x : Row) (j : Int) :
    run x 2 (j+2) = (x j ^^ ((x (j+1) == x (j+2)) && (x (j+3) || x (j+4)))) := by
  simp only [run, step]
  rw [← table]
  congr 3 <;> omega

def toggle (v a b : Bool) := v ^^ (a && b)

/-- The four data cells are followed by four zeros per intended use.
The environment on either side of that interval is arbitrary. -/
structure Word (x : Row) (j : Int) (v a b : Bool) (n : Nat) : Prop where
  target : x j = v
  first : x (j+1) = a
  pad : x (j+2) = true
  second : x (j+3) = b
  guard : ∀ k : Int, j+4 ≤ k → k < j+4+4*n → x k = false

variable {x : Row} {j : Int} {v a b : Bool} {n : Nat}

theorem Word.gate (h : Word x j v a b (n+1)) :
    Word (run x 2) (j+2) (toggle v a b) a b n := by
  have keep (k : Int) (lo : j+1 ≤ k) (hi : k < j+4+4*n) : run x 2 (k+2) = x k := by
    rw [twice, h.guard (k+3) (by omega) (by omega), h.guard (k+4) (by omega) (by omega)]
    simp
  constructor
  · rw [twice, h.target, h.first, h.pad, h.second, h.guard _ (by omega) (by omega)]
    simp [toggle]
  · rw [show j+2+1 = j+1+2 by omega, keep _ (by omega) (by omega), h.first]
  · rw [keep _ (by omega) (by omega), h.pad]
  · rw [show j+2+3 = j+3+2 by omega, keep _ (by omega) (by omega), h.second]
  · intro k lo hi
    rw [show k = k-2+2 by omega, keep _ (by omega) (by omega), h.guard _ (by omega) (by omega)]

theorem Word.restore (h : Word x j v a b (n+2)) :
    Word (run x 4) (j+4) v a b n := by
  have eq := h.gate.gate
  rw [← run_add, show j+2+2 = j+4 by omega, show toggle (toggle v a b) a b = v by
    simp [toggle, Bool.xor_assoc]] at eq
  exact eq

/-- A blank suffix allows arbitrarily many repetitions. -/
theorem periodic (h : ∀ m, Word x j v a b m) (k : Nat) :
    Word (run x (4*k)) (j+4*k) v a b n ∧
    Word (run x (4*k+2)) (j+4*k+2) (toggle v a b) a b n := by
  have rep (m : Nat) : Word (run x (4*k)) (j+4*k) v a b m := by
    induction k generalizing m with
    | zero => simpa [run] using h m
    | succ k ih =>
      rw [Nat.mul_succ, run_add, show j+4*(↑(k+1):Int) = j+4*k+4 by omega]
      exact (ih (m+2)).restore
  exact ⟨rep _, by rw [run_add]; exact (rep _).gate⟩

end Rule30.Toffoli
