import Rule30.Weighted

/-!
Two scheduled bits of a single Rule 30 orbit recognize equal counts of
positive and negative signs. The program uses a fixed pair of packets
per sign, an interval of padding, and two copies with signs interchanged.
Neither the placement nor the sampling schedule uses the counts.

These probes are external. The machine has no instruction that branches
on the counter or reports equality to its own control state.
-/
namespace Rule30.Balance
open Weighted Packet

inductive Sign
  | pos
  | neg
  | dot
  deriving DecidableEq

def flip : Sign → Sign
  | .pos => .neg
  | .neg => .pos
  | .dot => .dot

/-- Both commands together restore register 1 and consume 652 cells. -/
def pair : Sign → List Op
  | .pos => [1,plus]
  | .neg => [minus,0]
  | .dot => [0,0]

def cost : Sign → Nat
  | .pos => 444
  | .neg => 420
  | .dot => 432

def pass (w : List Sign) := w.flatMap pair

def ticks (w : List Sign) := (w.map cost).sum

def height (w : List Sign) : Int := ↑(w.count .pos) - ↑(w.count .neg)

theorem bounds (w : List Sign) :
    -(w.length : Int) ≤ height w ∧ height w ≤ (w.length : Int) := by
  have p := List.count_le_length (l:=w) (a:=Sign.pos)
  have n := List.count_le_length (l:=w) (a:=Sign.neg)
  unfold height
  omega

theorem latency (w : List Sign) : (ticks w : Int) = 432*↑w.length + 12*height w := by
  unfold ticks height
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp only [List.map_cons, List.sum_cons, List.length_cons,
      List.count_cons, cost] <;> simp <;> omega

theorem flipped (w : List Sign) : height (w.map flip) = -height w := by
  unfold height
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp only [List.map_cons, List.count_cons, flip] <;> simp <;> omega

variable {x : Row} {j : Int} {cs : List Op}

private theorem pair_step (a : Sign) (h : Ready x j 1 (pair a ++ cs)) :
    Ready (run x (cost a)) (j+↑(cost a)-652) 1 cs := by
  cases a with
  | pos =>
    change Ready x j 1 (1::plus::cs) at h
    have u := h.next.next
    change Ready (run (run x 216) 228) (j+216-326+228-326) 1 cs at u
    rw [← run_add, show j+216-326+228-326 = j+444-652 by omega] at u
    exact u
  | neg =>
    change Ready x j 1 (minus::0::cs) at h
    have u := h.next.next
    change Ready (run (run x 204) 216) (j+204-326+216-326) 1 cs at u
    rw [← run_add, show j+204-326+216-326 = j+420-652 by omega] at u
    exact u
  | dot =>
    change Ready x j 1 (0::0::cs) at h
    have u := h.next.next
    change Ready (run (run x 216) 216) (j+216-326+216-326) 1 cs at u
    rw [← run_add, show j+216-326+216-326 = j+432-652 by omega] at u
    exact u

/-- One pass adds the signed time correction while preserving the entire
remaining tape. The register always returns to its starting state. -/
theorem pass_step (w : List Sign) (h : Ready x j 1 (pass w ++ cs)) :
    Ready (run x (ticks w)) (j+↑(ticks w)-652*↑w.length) 1 cs := by
  induction w generalizing x j with
  | nil => simpa [ticks, pass, run] using h
  | cons a w ih =>
    rw [show pass (a::w) = pair a ++ pass w by rfl, List.append_assoc] at h
    have u := ih (pair_step a h)
    rw [← run_add] at u
    rw [show ticks (a::w) = cost a + ticks w by rfl, List.length_cons,
      show j+↑(cost a+ticks w)-652*↑(w.length+1) =
        j+↑(cost a)-652+↑(ticks w)-652*↑w.length by omega]
    exact u

private theorem pad_step (h : Ready x j 1 (pad::cs)) :
    Ready (run x 12) (j-8) 1 cs := by
  rw [show j-8 = j+12-20 by omega]
  exact h.next

private theorem pads (n : Nat) (h : Ready x j 1 (List.replicate n pad ++ cs)) :
    Ready (run x (12*n)) (j-8*↑n) 1 cs := by
  induction n generalizing x j with
  | zero => simpa [run] using h
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append] at h
    have u := ih (pad_step h)
    rw [← run_add] at u
    rwa [show 12*(n+1) = 12+12*n by omega, show j-8*↑(n+1) = j-8-8*↑n by omega]

private theorem more_pads (n : Nat) (h : Ready x j 1 []) :
    Ready (run x (12*n)) (j-8*↑n) 1 [] := by
  induction n generalizing x j with
  | zero => simpa [run]
  | succ n ih =>
    have u := ih (pad_step h.pad_extra)
    rw [← run_add] at u
    rwa [show 12*(n+1) = 12+12*n by omega, show j-8*↑(n+1) = j-8-8*↑n by omega]

def twice (w : List Sign) :=
  pass (w.map flip) ++ pass (w.map flip)

/-- Execution order. The first pass lies nearest to the initial register.
Each input sign contributes two packets in each of the three passes. -/
def program (w : List Sign) :=
  pass w ++ (List.replicate (2*w.length) pad ++ twice w)

def start (w : List Sign) : Int := 228*↑w.length

def seed (w : List Sign) : Row := initial (start w) 1 (program w)

/-- Only the specified register and the tape to its left are needed. -/
def Prepared (x : Row) (w : List Sign) := Ready x (start w) 1 (program w)

theorem prepared (w : List Sign) : Prepared (seed w) w :=
  initialized _ _ _

private theorem cells_append (u v : List Op) : cells (u++v) = cells u + cells v := by
  induction u with
  | nil => simp [cells]
  | cons a u ih => simp only [List.cons_append, cells, ih, Nat.add_assoc]

private theorem cells_pass (w : List Sign) : cells (pass w) = 652*w.length := by
  have each (a : Sign) : cells (pair a) = 652 := by cases a <;> decide
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [show pass (a::w) = pair a ++ pass w by rfl, cells_append, each, ih, List.length_cons]
    omega

theorem cells_program (w : List Sign) : cells (program w) = 1996*w.length := by
  have fill (n : Nat) : cells (List.replicate n pad) = 20*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, cells, ih, show width pad = 20 by decide]
      omega
  simp only [program, twice, cells_append, fill, cells_pass, List.length_map]
  omega

/-- The finite patch occupies [-1768m, 228m+16). Outwards from its left
edge is a fixed 20-bit period. The background to its right is blank. -/
theorem backgrounds (w : List Sign) :
    (∀ i : Int, i < -1768*↑w.length → seed w i =
      (code pad).testBit (19-(-1768*↑w.length-1-i).toNat%20)) ∧
    (∀ i : Int, i ≥ 228*↑w.length+16 → seed w i = false) := by
  have result := tails (start w) 1 (program w)
  rw [cells_program, show start w - ↑(1996*w.length) = -1768*↑w.length by unfold start; omega]
    at result
  exact result

/-- At time 444m, exactly m-h of the 2m padding tiles have been read. -/
theorem first (w : List Sign) (h : Prepared x w) :
    Ready (run x (444*w.length)) (20*height w) 1
      (List.replicate (↑w.length+height w).toNat pad ++ twice w) := by
  have bound := bounds w
  have time := latency w
  let n := (↑w.length-height w).toNat
  have got := pass_step (x:=x) (j:=start w) (cs:=List.replicate (2*w.length) pad ++ twice w) w h
  have split : 2*w.length = n+(↑w.length+height w).toNat := by unfold n; omega
  rw [split, ← List.replicate_append_replicate, List.append_assoc] at got
  have mid := pads n got
  rw [← run_add] at mid
  unfold start at mid
  unfold n at mid
  rw [show ticks w + 12*(↑w.length-height w).toNat = 444*w.length by omega,
      show 228*↑w.length+↑(ticks w)-652*↑w.length-8*↑(↑w.length-height w).toNat =
        20*height w by omega] at mid
  exact mid

/-- From the first checkpoint, finish the padding, run two opposite passes
and read m+h tiles of the periodic left tail. The signed displacement flips. -/
theorem second (w : List Sign) (h : Prepared x w) :
    Ready (run x (1332*w.length)) (-456*↑w.length-20*height w) 1 [] := by
  let n := (↑w.length+height w).toNat
  let v := w.map flip
  have pair := pads n (first w h)
  have one := pass_step (cs:=pass v) v pair
  have two := pass_step (cs:=[]) v (by simpa only [List.append_nil] using one)
  have done := more_pads n two
  rw [← run_add, ← run_add, ← run_add, ← run_add] at done
  have bound := bounds w
  have time := latency v
  have len : v.length = w.length := List.length_map flip
  rw [len, show height v = -height w from flipped w] at time
  have eq : (n : Int) = ↑w.length+height w := by unfold n; omega
  rw [len, show 444*w.length+(12*n+(ticks v+(ticks v+12*n))) = 1332*w.length by omega,
    show 20*height w-8*↑n+↑(ticks v)-652*↑w.length+↑(ticks v)-652*↑w.length-8*↑n =
      -456*↑w.length-20*height w by omega] at done
  exact done

private theorem pad_at {k n : Nat} (h : Tape x j (List.replicate n pad ++ cs))
    (pos : 0 < k) (lo : k ≤ n) : Has x (j-20*↑k) 20 (code pad) := by
  induction n generalizing j k with
  | zero => omega
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, Tape, show width pad = 20 by decide] at h
    by_cases one : k = 1
    · simpa [one] using h.1
    have t := ih (k:=k-1) h.2 (by omega) (by omega)
    rwa [show j-20*↑k = j-↑(20:Nat)-20*↑(k-1) by omega]

private theorem low (h : Ready x j 1 cs) : x (j+14) = false :=
  (h.reg 14 (by decide)).symm.trans (by decide)

private theorem high (h : Has x j 20 (code pad)) : x (j+14) = true :=
  (h 14 (by decide)).symm.trans (by decide)

/-- A positive excess leaves the first probe inside the unread padding. -/
theorem positive (w : List Sign) (h : Prepared x w) (pos : 0 < height w) :
    run x (444*w.length) 14 = true := by
  have hit := high (pad_at (k:=(height w).toNat) (first w h).tape (by omega) (by omega))
  rwa [show 20*height w-20*↑(height w).toNat+14 = 14 by omega] at hit

/-- A negative excess leaves the second probe inside the periodic tail. -/
theorem negative (w : List Sign) (h : Prepared x w) (neg : height w < 0) :
    run x (1332*w.length) (-456*↑w.length+14) = true := by
  have hit := high ((second w h).tape (-height w-1).toNat)
  rwa [show -456*↑w.length-20*height w-20*(↑(-height w-1).toNat+1)+14 =
    -456*↑w.length+14 by omega] at hit

/-- The same two single-cell probes work with any continuation to the right.
Both probe locations and both times are functions of input length alone. -/
theorem samples (w : List Sign) (h : Prepared x w) :
    (run x (444*w.length) 14 = false ∧ run x (1332*w.length) (-456*↑w.length+14) = false)
    ↔ w.count .pos = w.count .neg := by
  constructor
  · rintro ⟨a,b⟩
    have p : ¬0 < height w := fun pos => by rw [positive w h pos] at a; contradiction
    have n : ¬height w < 0 := fun neg => by rw [negative w h neg] at b; contradiction
    unfold height at *
    omega
  · intro same
    have zero : height w = 0 := by unfold height; omega
    exact ⟨by simpa [zero] using low (first w h), by simpa [zero] using low (second w h)⟩

/-- Equality of positive and negative counts on a single orbit, including
the empty input. Dots contribute one position to the word and no weight. -/
theorem counts (w : List Sign) :
    (run (seed w) (444*w.length) 14 = false ∧
      run (seed w) (1332*w.length) (-456*↑w.length+14) = false)
    ↔ w.count .pos = w.count .neg :=
  samples w (prepared w)

end Rule30.Balance
