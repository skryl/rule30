import Rule30.Displacement

/-!
A terminal NAND between a packet machine's signed delay modulo two and
its final state. A four-cell clock and two guard tiles precede the finite
packet list in space. On each 12-tick sample the clock flips and the guard
survives until the packets finish. Two samples later a marker rises and
the NAND is available. We make no claim about subsequent computation.

All offsets are in a frame moving right by one site per tick. The proof
requires no information to either side of the initial finite block.
-/
namespace Rule30.PhaseGate
open Plan.Packed Packet Weighted

/-- The tile A is 00001000111000 in increasing site order, low bit first. -/
def guard : Nat := join 1 14 0x710 0x710

/-- The two phases, 1001 and 1101. -/
def clock (b : Bool) : Nat := if b then 0xb else 0x9

def header (b : Bool) := join 1 4 (clock b) guard

/-- The finite part of Weighted.Tape, ending on the left with two A tiles
instead of an infinite stream of padding. The register begins at j. -/
def Rail (x : Row) (j : Int) : List Op → Prop
  | [] => Has x (j-28) 28 guard
  | c::cs => Has x (j-width c) (width c) (code c) ∧ Rail x (j-width c) cs

variable {x y : Row} {j a : Int} {cs : List Op} {q : Q} {c : Op} {b : Bool}

theorem Rail.guard_at (h : Rail x j cs) : Has x (j-↑(cells cs)-28) 28 guard := by
  induction cs generalizing j with
  | nil => simpa [cells, Rail] using h
  | cons c cs ih =>
    rw [Rail] at h
    rw [cells, Int.natCast_add, show j-(↑(width c)+↑(cells cs)) =
      j-↑(width c)-↑(cells cs) by omega]
    exact ih h.2

private theorem Rail.shift (h : Rail x j cs)
    (same : ∀ i, j-↑(cells cs)-28 ≤ i → i < j → y (i+12) = x i) :
    Rail y (j+12) cs := by
  induction cs generalizing j with
  | nil =>
    rw [cells] at same
    intro i hi
    rw [h i hi, show j+12-28+↑i = j-28+↑i+12 by omega, same _ (by omega) (by omega)]
  | cons c cs ih =>
    rw [Rail] at h ⊢
    rw [cells, Int.natCast_add] at same
    constructor
    · intro i hi
      rw [h.1 i hi, show j+12-↑(width c)+↑i = j-↑(width c)+↑i+12 by omega,
        same _ (by omega) (by omega)]
    · rw [show j+12-↑(width c) = j-↑(width c)+12 by omega]
      exact ih h.2 (fun i lo hi => same i (by omega) (by omega))

private theorem suffix {n v : Nat} {r : Fin 3} (input : Has x j (n+24) v)
    (ok : agree n (evolve v 12) v = true ∧ agree 24 (v >>> n) (seam r) = true) :
    Has x (j+↑n) 24 (seam r) ∧ ∀ i, j ≤ i → i < j+↑n → run x 12 (i+12) = x i := by
  have last : Has x (j+↑n) 24 (v >>> n) := by
    intro i hi
    rw [Nat.testBit_shiftRight, input (n+i) (by omega)]
    congr 1
    omega
  refine ⟨last.replace (Nat.le_refl _) ok.2,?_⟩
  intro i lo hi
  have out := (input.after (m:=n) 12 (by omega)).replace (Nat.le_refl _) ok.1
  have eq := (out (i-j).toNat (by omega)).symm.trans (input _ (by omega))
  rwa [show j+↑(i-j).toNat = i by omega, show j+↑(12:Nat)+↑(i-j).toNat = i+12 by omega] at eq

/-- The first four guard cells reproduce from the guard alone. Its last
24 cells form seam 0, so the ordinary packet join tests apply from here. -/
private theorem Rail.safe (h : Rail x j cs) :
    (∃ r, Has x (j-24) 24 (seam r)) ∧
    ∀ i, j-↑(cells cs)-28 ≤ i → i < j-24 → run x 12 (i+12) = x i := by
  induction cs generalizing j with
  | nil =>
    have cert := suffix (r:=0) (n:=4) (x:=x) (j:=j-28) (v:=guard) h (by decide +kernel)
    rw [show j-28+↑(4:Nat) = j-24 by omega] at cert
    exact ⟨⟨0, cert.1⟩, by simpa [cells] using cert.2⟩
  | cons c cs ih =>
    rw [Rail] at h
    obtain ⟨⟨r,last⟩,prev⟩ := ih h.2
    have word := h.1
    rw [show j-↑(width c) = j-↑(width c)-24+↑(24:Nat) by omega] at word
    have strip := last.append word
    rw [Nat.add_comm] at strip
    obtain ⟨tail,next⟩ := suffix strip (join_ok r c)
    rw [show j-↑(width c)-24+↑(width c) = j-24 by omega] at tail next
    refine ⟨⟨_,tail⟩,?_⟩
    rw [cells, Int.natCast_add]
    intro i lo hi
    by_cases early : i < j-↑(width c)-24
    · exact prev _ (by omega) early
    exact next _ (by omega) hi

/-- Strengthen the weighted verifier to keep the bounded tape at *every*
intermediate check, including both ends of a packet's duration. -/
private theorem Rail.verify_all {s target n v t : Nat} (h : Rail x j cs)
    (last : Has x (j-24) 24 s) (input : Has x (j-24) n v)
    (ok : verify s target n v t = true) :
    (∀ k ≤ t, Rail (run x (12*k)) (j+↑(12*k)) cs) ∧
    Has (run x (12*t)) (j+↑(12*t)) 16 target := by
  induction t generalizing x j n v with
  | zero =>
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at ok
    have reg := (Has.split (n:=24) (m:=16) (input.replace ok.1 ok.2)).2
    constructor
    · intro k hk
      have := Nat.eq_zero_of_le_zero hk
      simpa [this,run]
    · simpa [run] using reg
  | succ t ih =>
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at ok
    have mid := chunk_sound input 4 (by have := ok.1.1; omega)
    rw [show 3*4 = 12 by decide, show j-24+↑(12:Nat) = j+12-24 by omega] at mid
    have same := mid.replace ok.1.1 ok.1.2
    have moved : Rail (run x 12) (j+12) cs := by
      apply h.shift
      intro i lo hi
      by_cases far : i < j-24
      · exact h.safe.2 i lo far
      have eq := (same (i-(j-24)).toNat (by omega)).symm.trans (last _ (by omega))
      rwa [show j+12-24+↑(i-(j-24)).toNat = i+12 by omega,
        show j-24+↑(i-(j-24)).toNat = i by omega] at eq
    obtain ⟨rail,reg⟩ := ih moved same mid ok.2
    constructor
    · intro k hk
      cases k with
      | zero => simpa [run]
      | succ k =>
        rw [show 12*(k+1) = 12+12*k by omega, run_add, Int.natCast_add, ← Int.add_assoc]
        exact rail k (by omega)
    · rw [show 12*(t+1) = 12+12*t by omega, run_add, Int.natCast_add, ← Int.add_assoc]
      exact reg

/-- The reference position a is the start of the four clock cells. -/
structure Supply (x : Row) (a : Int) (q : Q) (cs : List Op) : Prop where
  rail : Rail x (a+32+↑(cells cs)) cs
  reg : Has x (a+32+↑(cells cs)) 16 (trit.state q)

theorem Supply.next (h : Supply x a q (c::cs)) :
    (∀ k ≤ units c q, Has (run x (12*k)) (a+↑(12*k)+4) 28 guard) ∧
    Supply (run x (12*units c q)) (a+↑(12*units c q)) (act c q) cs := by
  obtain ⟨rail,reg⟩ := h
  rw [Rail] at rail
  rw [cells, Int.natCast_add,
    show a+32+(↑(width c)+↑(cells cs))-↑(width c) = a+32+↑(cells cs) by omega] at rail
  rw [cells, Int.natCast_add, show a+32+(↑(width c)+↑(cells cs)) =
    a+32+↑(cells cs)+↑(width c) by omega] at reg
  obtain ⟨r,last⟩ := rail.2.safe.1
  have strip := rail.1.append reg
  have whole := last.append (m:=width c+16) (b:=join 1 (width c) (code c) (trit.state q))
    (by rw [show a+32+↑(cells cs)-24+↑(24:Nat) = a+32+↑(cells cs) by omega]; exact strip)
  obtain ⟨track,out⟩ := rail.2.verify_all last whole (gates r c q)
  constructor
  · intro k hk
    have g := (track k hk).guard_at
    rwa [show a+32+↑(cells cs)+↑(12*k)-↑(cells cs)-28 = a+↑(12*k)+4 by omega] at g
  have carried := track _ (Nat.le_refl _)
  rw [show a+32+↑(cells cs)+↑(12*units c q) = a+↑(12*units c q)+32+↑(cells cs) by omega]
    at carried out
  exact ⟨carried,out⟩

def beats (q : Q) : List Op → Nat
  | [] => 0
  | c::cs => units c q + beats (act c q) cs

theorem ticks (q : Q) (cs : List Op) : duration q cs = 12*beats q cs := by
  induction cs generalizing q with
  | nil => rfl
  | cons c cs ih => rw [duration, beats, ih, Nat.mul_add]

theorem Supply.complete (h : Supply x a q cs) :
    (∀ k ≤ beats q cs, Has (run x (12*k)) (a+↑(12*k)+4) 28 guard) ∧
    Has (run x (12*beats q cs)) (a+↑(12*beats q cs)+32) 16 (trit.state (result q cs)) := by
  induction cs generalizing x a q with
  | nil =>
    constructor
    · intro k hk
      rw [beats] at hk
      have := Nat.eq_zero_of_le_zero hk
      simpa [this, cells, run, show a+32-28 = a+4 by omega] using h.rail.guard_at
    · simpa [beats, run, cells, result] using h.reg
  | cons c cs ih =>
    obtain ⟨before,after⟩ := h.next
    obtain ⟨guarded,reg⟩ := ih after
    rw [beats, result]
    constructor
    · intro k hk
      by_cases first : k ≤ units c q
      · exact before k first
      have g := guarded (k-units c q) (by omega)
      rw [← run_add, show 12*units c q+12*(k-units c q) = 12*k by omega,
        show a+↑(12*units c q)+↑(12*(k-units c q))+4 = a+↑(12*k)+4 by omega] at g
      exact g
    · rw [Nat.mul_add, run_add, Int.natCast_add, ← Int.add_assoc]
      exact reg

structure Prepared (x : Row) (a : Int) (q : Q) (cs : List Op) : Prop where
  start : Has x a 4 (clock false)
  tape : Supply x a q cs

def parity (k : Nat) := decide (k%2 = 1)

private theorem parity_succ (k : Nat) : parity (k+1) = !parity k := by
  unfold parity
  by_cases even : k%2 = 0
  · simp [show (k+1)%2 = 1 by omega,even]
  · simp [show (k+1)%2 = 0 by omega, show k%2 = 1 by omega]

private theorem flip (h : Has x a 32 (header b)) :
    Has (run x 12) (a+12) 4 (clock (!b)) := by
  have ok : ∀ z : Bool, agree 4 (evolve (header z) 12) (clock (!z)) = true := by
    decide +kernel
  exact (h.after (m:=4) 12 (by decide)).replace (Nat.le_refl _) (ok b)

/-- Before and at completion the entire clock and both guard tiles are
known at every 12-tick sample, even inside a variable-duration command. -/
theorem Prepared.trace (h : Prepared x a q cs) (k : Nat) (hk : k ≤ beats q cs) :
    Has (run x (12*k)) (a+↑(12*k)) 32 (header (parity k)) := by
  have guards := h.tape.complete.1
  have pulse : Has (run x (12*k)) (a+↑(12*k)) 4 (clock (parity k)) := by
    induction k with
    | zero => simpa [run, parity] using h.start
    | succ k ih =>
      have both := (ih (by omega)).append (guards k (by omega))
      rw [Nat.mul_succ, run_add, Int.natCast_add, ← Int.add_assoc, parity_succ]
      exact flip both
  exact pulse.append (guards k hk)

/-- The signed delay supplies the phase because the nominal duration
of each full command is an even number of samples. -/
def bit (q : Q) (cs : List Op) := decide (total q cs % 2 = 1)

theorem phase_eq (q : Q) (p : Plain cs) : parity (beats q cs) = bit q cs := by
  have dt := duration_eq q p
  rw [ticks] at dt
  unfold parity bit
  rw [show beats q cs % 2 = (total q cs % 2).toNat by omega]
  simp only [decide_eq_decide]
  omega

def nand (b : Bool) (q : Q) := !(b && decide (q = 2))

private theorem terminal_table : ∀ b q,
    let v := join 1 32 (header b) (trit.state q)
    let u := chunk 48 v 4
    let z := chunk 48 v 8
    9 < u.1 ∧ u.2.testBit 9 = false ∧
    9 < z.1 ∧ z.2.testBit 9 = true ∧ z.2.testBit 1 = b ∧ z.2.testBit 0 = nand b q := by
  decide +kernel

/-- The marker is low after 12 ticks. After 24 it has risen, the phase
is readable again, and cell zero holds the physical NAND output. -/
theorem terminal (h : Has x a 32 (header b)) (r : Has x (a+32) 16 (trit.state q)) :
    run x 12 (a+12+9) = false ∧ run x 24 (a+24+9) = true ∧
    run x 24 (a+24+1) = b ∧ run x 24 (a+24) = nand b q := by
  have full := h.append r
  obtain ⟨su,lo,sz,hi,phase,out⟩ := terminal_table b q
  have u := chunk_sound full 4 (Nat.lt_trans (by decide : 0 < 9) su)
  have z := chunk_sound full 8 (Nat.lt_trans (by decide : 0 < 9) sz)
  refine ⟨(u 9 su).symm.trans lo, (z 9 sz).symm.trans hi, ?_, ?_⟩
  · exact (z 1 (Nat.lt_trans (by decide : 1 < 9) sz)).symm.trans phase
  · have eq := (z 0 (Nat.lt_trans (by decide : 0 < 9) sz)).symm.trans out
    rwa [Int.natCast_zero, Int.add_zero] at eq

/-- Sample t ticks after initialization, offset i from the moving clock. -/
def read (x : Row) (a : Int) (t : Nat) (i : Int) := run x t (a+↑t+i)

def stop (q : Q) (cs : List Op) := duration q cs + 24

theorem stop_eq (q : Q) (p : Plain cs) :
    (stop q cs : Int) = 216*↑cs.length + 12*total q cs + 24 := by
  rw [stop, Int.natCast_add, duration_eq q p]
  rfl

theorem Prepared.at_end (h : Prepared x a q cs) (p : Plain cs) :
    read x a (duration q cs) 1 = bit q cs := by
  have head := h.trace _ (Nat.le_refl _)
  rw [phase_eq q p] at head
  have val : ∀ b, (header b).testBit 1 = b := by decide +kernel
  rw [read,ticks]
  exact (head 1 (by decide)).symm.trans (val _)

private theorem Prepared.after (h : Prepared x a q cs) (p : Plain cs) :
    read x a (duration q cs+12) 9 = false ∧
    read x a (stop q cs) 9 = true ∧
    read x a (stop q cs) 1 = bit q cs ∧
    read x a (stop q cs) 0 = nand (bit q cs) (result q cs) := by
  have head := h.trace _ (Nat.le_refl _)
  rw [phase_eq q p] at head
  simp only [read, stop, ticks, run_add, Int.natCast_add, ← Int.add_assoc, Int.add_zero]
  exact terminal head h.tape.complete.2

theorem Prepared.quiet (h : Prepared x a q cs) (p : Plain cs) (k : Nat) (early : 12*k < stop q cs) :
    read x a (12*k) 9 = false := by
  by_cases running : k ≤ beats q cs
  · have head := h.trace k running
    have low : ∀ b, (header b).testBit 9 = false := by decide +kernel
    exact (head 9 (by decide)).symm.trans (low _)
  rw [stop, ticks] at early
  rw [show 12*k = duration q cs+12 by rw [ticks]; omega]
  exact (h.after p).1

/-- All earlier samples of the marker are low. At its first high sample
the other two moving probes read the signed parity and the NAND result. -/
theorem collision (p : Plain cs) (h : Prepared x a q cs) :
    (∀ k : Nat, 12*k < stop q cs → read x a (12*k) 9 = false) ∧
    read x a (stop q cs) 9 = true ∧ read x a (stop q cs) 1 = bit q cs ∧
    read x a (stop q cs) 0 = nand (bit q cs) (result q cs) :=
  ⟨h.quiet p, (h.after p).2⟩

/-- Poll offset 9 every twelve ticks. Stop at the first high sample or
the specified limit. No count, final state or packet list is passed in. -/
def poll (x : Row) (a : Int) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let k := poll x a n
    if read x a (12*k) 9 then k else n+1

private theorem stop_ticks (q : Q) (cs : List Op) : stop q cs = 12*(beats q cs+2) := by
  rw [stop, ticks]
  omega

theorem first_high (p : Plain cs) (h : Prepared x a q cs) (n : Nat) :
    poll x a n = min n (beats q cs+2) := by
  induction n with
  | zero => simp [poll]
  | succ n ih =>
    rw [poll, ih]
    by_cases before : n < beats q cs+2
    · rw [Nat.min_eq_left (Nat.le_of_lt before), Nat.min_eq_left before]
      simp [h.quiet p n (by rw [stop_ticks]; omega)]
    · have reached : beats q cs+2 ≤ n := by omega
      rw [Nat.min_eq_right reached, Nat.min_eq_right (by omega : beats q cs+2 ≤ n+1)]
      simp [← stop_ticks, (collision p h).2.1]

/-- A length-only limit suffices for the search. Return the physical
tick, NAND bit and parity bit, in that order. -/
def report (x : Row) (a : Int) (n : Nat) : Nat × Bool × Bool :=
  let t := 12*poll x a (19*n+2)
  (t, read x a t 0, read x a t 1)

theorem readout (p : Plain cs) (h : Prepared x a q cs) :
    report x a cs.length = (stop q cs, nand (bit q cs) (result q cs), bit q cs) := by
  have dt := stop_eq q p
  have bound := (total_bound q cs).2
  rw [stop_ticks] at dt
  have enough : beats q cs+2 ≤ 19*cs.length+2 := by omega
  obtain ⟨_,_,phase,out⟩ := collision p h
  simp only [report, first_high p h, Nat.min_eq_right enough, ← stop_ticks, phase, out]

/-- A canonical finite input with blank exteriors. -/
def seed (q : Q) (cs : List Op) : Row := fun i =>
  if i < 0 then false
  else if i < 32 then (header false).testBit i.toNat
  else Weighted.initial (32+↑(cells cs)) q cs i

private theorem Rail.of_tape (tape : Tape y j cs)
    (guarded : Has x (a+j-↑(cells cs)-28) 28 guard)
    (eq : ∀ i : Int, j-↑(cells cs) ≤ i → i < j → x (a+i) = y i) :
    Rail x (a+j) cs := by
  induction cs generalizing j with
  | nil => simpa [Rail, cells] using guarded
  | cons c cs ih =>
    rw [Tape] at tape
    rw [Rail]
    rw [cells, Int.natCast_add] at guarded eq
    constructor
    · intro k hk
      rw [tape.1 k hk, show a+j-↑(width c)+↑k = a+(j-↑(width c)+↑k) by omega,
        eq _ (by omega) (by omega)]
    · rw [show a+j-↑(width c) = a+(j-↑(width c)) by omega]
      apply ih tape.2
      · rwa [show a+(j-↑(width c))-↑(cells cs)-28 =
          a+j-(↑(width c)+↑(cells cs))-28 by omega]
      · exact fun i lo hi => eq i (by omega) (by omega)

/-- Knowledge of the finite interval alone is sufficient, at any location.
Every cell outside it on the left and on the right can be arbitrary. -/
theorem prepare (q : Q) (cs : List Op)
    (eq : ∀ i : Int, 0 ≤ i → i < 48+↑(cells cs) → x (a+i) = seed q cs i) :
    Prepared x a q cs := by
  have full : Has x a 32 (header false) := by
    intro i hi
    rw [eq _ (by omega) (by omega)]
    simp [seed, show ¬(↑i:Int) < 0 by omega, show (↑i:Int) < 32 by omega]
  obtain ⟨clk,tiles⟩ := Has.split (n:=4) (m:=28) (a:=clock false) (b:=guard) full
  have nominal := Weighted.initialized (32+↑(cells cs)) q cs
  refine ⟨clk,?_,?_⟩
  · rw [Int.add_assoc]
    apply Rail.of_tape nominal.tape
    · rwa [show a+(32+↑(cells cs))-↑(cells cs)-28 = a+↑(4:Nat) by omega]
    · intro i lo hi
      rw [eq _ (by omega) (by omega)]
      simp [seed, show ¬i < 0 by omega, show ¬i < 32 by omega]
  · intro k hk
    rw [nominal.reg k hk, show a+32+↑(cells cs)+↑k = a+(32+↑(cells cs)+↑k) by omega,
      eq _ (by omega) (by omega), seed, if_neg (by omega), if_neg (by omega)]

theorem seeded (q : Q) (cs : List Op) : Prepared (seed q cs) 0 q cs :=
  prepare q cs (by intros; simp)

theorem cells_eq (p : Plain cs) : cells cs = 326*cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [cells, width, if_neg (p c (by simp)), ih p.tail, List.length_cons]
    omega

theorem finite (q : Q) (p : Plain cs) (i : Int)
    (out : i < 0 ∨ 48+326*↑cs.length ≤ i) : seed q cs i = false := by
  rcases out with low | high
  · simp [seed,low]
  rw [seed, if_neg (by omega), if_neg (by omega)]
  exact (Weighted.tails _ _ _).2 i (by rw [cells_eq p]; omega)

/-- The terminal phase-sensitive gate on the canonical finite patch. -/
theorem gate (q : Q) (p : Plain cs) :
    report (seed q cs) 0 cs.length =
      (stop q cs, nand (bit q cs) (result q cs), bit q cs) :=
  readout p (seeded q cs)

/-- Four demonstrations with the same initial register, length and clock.
The first command swaps 0 and 1 in either case but can save twelve ticks.
The second restores state 1. The last sets the state to 0 or 2. -/
def exampleWord (delay data : Bool) : List Op :=
  [if delay then minus else 0, 0, if data then 1 else 0]

/-- Every input combination occurs. A negative unit of signed delay has
odd parity, and advances the first high marker from tick 672 to 660. -/
theorem truth_table (delay data : Bool) :
    report (seed 1 (exampleWord delay data)) 0 3 =
      (if delay then 660 else 672, !(delay && data), delay) := by
  have plain : Plain (exampleWord delay data) := by
    cases delay <;> cases data <;> simp [Plain, exampleWord, pad, minus]
  have out := gate 1 plain
  change report (seed 1 (exampleWord delay data)) 0 3 = _ at out
  rw [out]
  cases delay <;> cases data <;> decide +kernel

end Rule30.PhaseGate
