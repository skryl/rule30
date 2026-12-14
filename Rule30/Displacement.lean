import Rule30.Weighted

/-!
A signed blind counter with a three-state controller. The accumulated
integer is stored as a displacement. Both outputs can be recovered at
a single input-length-dependent tick without knowing the count.
-/
namespace Rule30.Weighted
open Packet

def Plain (u : List Op) := ∀ c ∈ u, c ≠ pad

def result (q : Q) : List Op → Q
  | [] => q
  | c::cs => result (act c q) cs

def duration (q : Q) : List Op → Nat
  | [] => 0
  | c::cs => 12*units c q + duration (act c q) cs

def weight (c : Op) (q : Q) : Int :=
  if c = plus ∧ q = 2 then 1 else if c = minus ∧ q = 1 then -1 else 0

def total (q : Q) : List Op → Int
  | [] => 0
  | c::cs => weight c q + total (act c q) cs

variable {x : Row} {j : Int} {q : Q} {cs : List Op}

theorem Plain.tail {c : Op} (p : Plain (c::cs)) : Plain cs :=
  fun d hd => p d (List.mem_cons_of_mem _ hd)

theorem duration_eq (q : Q) (p : Plain cs) :
    (duration q cs : Int) = 216*↑cs.length + 12*total q cs := by
  have step : ∀ c q, c ≠ pad → (12:Int)*↑(units c q) = 216 + 12*weight c q := by
    decide +kernel
  induction cs generalizing q with
  | nil => rfl
  | cons c cs ih =>
    have h := step c q (p c (by simp))
    rw [duration,total,List.length_cons,Int.natCast_add,ih _ p.tail]
    omega

theorem total_bound (q : Q) (u : List Op) :
    -(u.length:Int) ≤ total q u ∧ total q u ≤ ↑u.length := by
  induction u generalizing q with
  | nil => exact ⟨Int.le_refl _,Int.le_refl _⟩
  | cons c cs ih =>
    have h := ih (act c q)
    have small : -1 ≤ weight c q ∧ weight c q ≤ 1 := by unfold weight; split; decide; split <;> decide
    rw [total,List.length_cons]
    omega

theorem Ready.prefix {u : List Op} (h : Ready x j q (u++cs)) (p : Plain u) :
    Ready (run x (duration q u)) (j+↑(duration q u)-326*↑u.length) (result q u) cs := by
  induction u generalizing x j q with
  | nil => simpa [result,duration,run]
  | cons c u ih =>
    rw [List.cons_append] at h
    have moved := ih h.next p.tail
    have w : width c = 326 := if_neg (p c (by simp))
    rw [duration,result,run_add,List.length_cons]
    rw [w] at moved
    rwa [show j + ↑(12*units c q + duration (act c q) u) - 326*↑(u.length+1) =
      j+↑(12*units c q)-↑(326:Nat)+↑(duration (act c q) u)-326*↑u.length by omega]

theorem Ready.wait (h : Ready x j q []) (n : Nat) :
    Ready (run x (12*n)) (j-8*↑n) q [] := by
  induction n with
  | zero => simpa [run]
  | succ n ih =>
    have step := ih.pad_extra.next
    change Ready (run (run x (12*n)) 12) (j-8*↑n+12-20) q [] at step
    rw [Nat.mul_succ,run_add,show j-8*↑(n+1) = j-8*↑n+12-20 by omega]
    exact step

/-- One common finishing time for every word of n full-size packets. -/
theorem displacement (p : Plain cs) (h : Ready x (118*↑cs.length) q cs) :
    Ready (run x (228*cs.length)) (20*total q cs) (result q cs) [] := by
  have start := Ready.prefix (cs:=[]) (by simpa using h : Ready x (118*↑cs.length) q (cs++[])) p
  let n := (↑cs.length-total q cs).toNat
  have final := start.wait n
  have bound := total_bound q cs
  have dt := duration_eq q p
  rw [← run_add, show duration q cs + 12*n = 228*cs.length by unfold n; omega,
    show 118*↑cs.length+↑(duration q cs)-326*↑cs.length-8*↑n =
      20*total q cs by unfold n; omega] at final
  exact final

/-- Offset of the first mismatch with an ordinary padding tile. -/
def phase : Q → Nat
  | 0 => 8
  | 1 => 14
  | 2 => 1

def unphase (d : Nat) : Q := if d = 8 then 0 else if d = 14 then 1 else 2

private theorem phase_ok : ∀ q, phase q < 16 ∧ unphase (phase q) = q ∧
    (trit.state q).testBit (phase q) ≠ (code pad).testBit (phase q) ∧
    ∀ k : Fin 16, k.val < phase q → (trit.state q).testBit k = (code pad).testBit k := by
  decide +kernel

/-- Starting at site b, return the first mismatch index or the length. -/
def scan (x : Row) (b : Int) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let r := scan x b n
    if r < n ∨ x (b+n) ≠ (code pad).testBit (n%20) then r else n+1

private theorem scan_first (b : Int) (k n : Nat) (hk : k < n)
    (earlier : ∀ i : Nat, i < k → x (b+i) = (code pad).testBit (i%20))
    (miss : x (b+k) ≠ (code pad).testBit (k%20)) : scan x b n = k := by
  have f (i : Nat) : scan x b i = min i k := by
    induction i with
    | zero => simp [scan]
    | succ i ih =>
      rw [scan,ih]
      rcases Nat.lt_trichotomy i k with lt|rfl|lt
      · simp [Nat.min_eq_left (Nat.le_of_lt lt),earlier i lt, Nat.min_eq_left lt]
      · simp [miss]
      · simp [Nat.min_eq_right (Nat.le_of_lt lt), lt, Nat.min_eq_right (by omega : k ≤ i+1)]
  exact (f n).trans (Nat.min_eq_right (by omega))

theorem Ready.locate {b : Int} {d n : Nat} (h : Ready x (b+20*↑d) q [])
    (enough : 20*d+16 ≤ n) : scan x b n = 20*d+phase q := by
  obtain ⟨size,_,different,same⟩ := phase_ok q
  apply scan_first _ _ _ (by omega)
  · intro i hi
    by_cases before : i < 20*d
    · have r := h.tape (d-i/20-1) (i%20) (by omega)
      rw [show b+20*↑d-20*(↑(d-i/20-1)+1)+↑(i%20) = b+↑i by omega] at r
      exact r.symm
    · have r := h.reg (i-20*d) (by omega)
      rw [same ⟨i-20*d,by omega⟩ (by simp; omega),
        show b+20*↑d+↑(i-20*d) = b+i by omega] at r
      rwa [show i%20 = i-20*d by omega,eq_comm]
  · have diff := h.reg (phase q) size
    rwa [show b+↑(20*d+phase q) = b+20*↑d+↑(phase q) by omega,
      show (20*d+phase q)%20 = phase q by omega,← diff]

def decode (x : Row) (n : Nat) : Q × Int :=
  let i := scan x (-20*↑n) (16+40*n)
  (unphase (i%20), ↑(i/20)-(n:Int))

theorem readout (p : Plain cs) (h : Ready x (118*↑cs.length) q cs) :
    decode (run x (228*cs.length)) cs.length = (result q cs,total q cs) := by
  let n := cs.length
  let d := ((n:Int)+total q cs).toNat
  have bound := total_bound q cs
  have hd : (d:Int) = ↑n+total q cs := by unfold d n; omega
  have loc := displacement p h
  rw [show 20*total q cs = -20*↑cs.length+20*↑d by unfold n at hd; omega] at loc
  unfold decode
  have gap := loc.locate (n:=16+40*cs.length) (by unfold n at hd; omega)
  obtain ⟨size,correct,_⟩ := phase_ok (result q cs)
  rw [gap]
  dsimp only
  rw [show (20*d+phase (result q cs))%20 = phase (result q cs) by omega,correct]
  congr 1
  unfold n at hd
  omega

theorem counter (q : Q) (p : Plain cs) :
    decode (run (initial (118*↑cs.length) q cs) (228*cs.length)) cs.length =
      (result q cs,total q cs) :=
  readout p (initialized _ _ _)

end Rule30.Weighted
