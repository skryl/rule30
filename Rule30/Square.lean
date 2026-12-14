import Rule30.Balance

/-!
A single fixed-site test for equal counts. Each input sign controls which
of two copies of the word contributes to the packet delay. Repeating this
for every sign multiplies the signed count by itself. The compiler copies
the word and inserts fixed commands. Only the proof uses the count.

The clock and the patch size grow quadratically in input length. The
output is sampled externally at a prescribed tick, without requiring an
instruction that reads or branches on the delay.
-/
namespace Rule30.Square
open Weighted Balance Packet

/-- State and elapsed ticks on a finite list of weighted commands. -/
def finish : List Op → Q → Q
  | [], q => q
  | c::cs, q => finish cs (act c q)

def duration : List Op → Q → Nat
  | [], _ => 0
  | c::cs, q => 12*units c q + duration cs (act c q)

private theorem append (u v : List Op) (q : Q) :
    finish (u++v) q = finish v (finish u q) ∧
    duration (u++v) q = duration u q + duration v (finish u q) ∧
    cells (u++v) = cells u + cells v := by
  induction u generalizing q with
  | nil => simp [finish, duration, cells]
  | cons c u ih =>
    obtain ⟨a,b,d⟩ := ih (act c q)
    simp only [List.cons_append, finish, duration, cells, a, b, d, Nat.add_assoc, and_self]

variable {x : Row} {j : Int}

theorem execute (u : List Op) (q : Q) (h : Ready x j q u) :
    Ready (run x (duration u q)) (j+↑(duration u q)-↑(cells u)) (finish u q) [] := by
  induction u generalizing x j q with
  | nil => simpa [duration, finish, cells, run]
  | cons c u ih =>
    have a := ih _ h.next
    rw [← run_add] at a
    rw [duration, cells, finish, show j+↑(12*units c q + duration u (act c q))-↑(width c+cells u)
        = j+↑(12*units c q)-↑(width c)+↑(duration u (act c q))-↑(cells u) by omega]
    exact a

/-- A block of n long packets changes state p to q and contributes
12h ticks beyond the nominal duration of 216n. The correction may be negative. -/
structure Effect (u : List Op) (p q : Q) (n : Nat) (h : Int) : Prop where
  length : u.length = n
  width : cells u = 326*n
  state : finish u p = q
  time : (duration u p : Int) = 216*↑n+12*h

theorem Effect.thenDo {u v : List Op} {p q r : Q} {m n : Nat} {h k : Int}
    (a : Effect u p q m h) (b : Effect v q r n k) : Effect (u++v) p r (m+n) (h+k) := by
  obtain ⟨state,time,size⟩ := append u v p
  rw [a.state] at state time
  constructor
  · rw [List.length_append, a.length, b.length]
  · rw [size, a.width, b.width, Nat.mul_add]
  · exact state.trans b.state
  · rw [time, Int.natCast_add, a.time, b.time]
    omega

def weight : Sign → Int
  | .pos => 1
  | .neg => -1
  | .dot => 0

private theorem height_cons (a : Sign) (w : List Sign) :
    height (a::w) = weight a + height w := by
  cases a <;> simp [height, weight, List.count_cons] <;> omega

/-- State 1 enables a delay. The same commands have zero net correction
in states 0 and 2, and restore the original state in all cases. -/
def lag (q : Q) (z : Int) := if q = 1 then z else 0

theorem pair_effect (a : Sign) (q : Q) : Effect (pair a) q q 2 (lag q (weight a)) := by
  cases a <;> constructor <;> decide +revert +kernel

theorem pass_effect (w : List Sign) (q : Q) :
    Effect (pass w) q q (2*w.length) (lag q (height w)) := by
  induction w with
  | nil => constructor <;> simp [pass, height, finish, duration, cells, lag]
  | cons a w ih =>
    rw [List.length_cons, show 2*(w.length+1) = 2+2*w.length by omega, height_cons,
      show lag q (weight a+height w) = lag q (weight a)+lag q (height w) by
        unfold lag; split <;> simp]
    exact (pair_effect a q).thenDo ih

/-- Two swaps select the initial state of a pair of passes. -/
def select : Sign → List Op
  | .pos => [0,0]
  | .neg => [1,0]
  | .dot => [0,1]

def chosen : Sign → Q
  | .pos => 1
  | .neg => 2
  | .dot => 0

private theorem choose (a : Sign) : Effect (select a) 1 (chosen a) 2 0 := by
  cases a <;> constructor <;> decide +kernel

private theorem undo (a : Sign) : Effect (select a).reverse (chosen a) 1 2 0 := by
  cases a <;> constructor <;> decide +kernel

private theorem swap (q : Q) : Effect [1] q (act 1 q) 1 0 := by
  constructor <;> decide +revert +kernel

/-- Positive signs enable the first pass, negative signs the second.
A dot leaves state 0 in both passes. The two swaps around the second
pass and the reversed selector restore state 1 for the next sign. -/
def stage (w : List Sign) (a : Sign) :=
  select a ++ pass w ++ [1] ++ pass (w.map flip) ++ [1] ++ (select a).reverse

theorem stage_effect (w : List Sign) (a : Sign) :
    Effect (stage w a) 1 1 (4*w.length+6) (weight a * height w) := by
  have u := ((((choose a).thenDo (pass_effect w _)).thenDo (swap _)).thenDo
    (pass_effect (w.map flip) _)).thenDo (swap _)
  have twice : ∀ q : Q, act 1 (act 1 q) = q := by decide +kernel
  rw [twice] at u
  have z := u.thenDo (undo a)
  have signed (h : Int) :
      0+lag (chosen a) h+0+lag (act 1 (chosen a)) (-h)+0+0 = weight a*h := by
    cases a with
    | pos => change 0+h+0+0+0+0 = 1*h; omega
    | neg => change 0+0+0+(-h)+0+0 = -1*h; omega
    | dot => change 0+0+0+0+0+0 = 0*h; omega
  rw [List.length_map, flipped, signed,
    show 2+2*w.length+1+2*w.length+1+2 = 4*w.length+6 by omega] at z
  exact z

/-- The product program uses the signs in u to control copies of v. -/
def product (u v : List Sign) := u.flatMap (stage v)

theorem product_effect (u v : List Sign) :
    Effect (product u v) 1 1 (u.length*(4*v.length+6)) (height u * height v) := by
  induction u with
  | nil => constructor <;> simp [product, height, finish, duration, cells]
  | cons a u ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm, height_cons, Int.add_mul]
    exact (stage_effect v a).thenDo ih

/-- Only input length determines the packet count, placement and clock. -/
def packets (m : Nat) := m*(4*m+6)

def start (m : Nat) : Int := 110*↑(packets m)+8*↑(m*m)

def clock (m : Nat) : Nat := 216*packets m+12*(m*m)

def program (w : List Sign) := product w w

def seed (w : List Sign) := initial (start w.length) 1 (program w)

def score (w : List Sign) : Nat := (height w).natAbs * (height w).natAbs

theorem program_effect (w : List Sign) :
    Effect (program w) 1 1 (packets w.length) (score w) := by
  rw [score, Int.natAbs_mul_self]
  exact product_effect w w

theorem score_le (w : List Sign) : score w ≤ w.length*w.length := by
  have h := bounds w
  have le : (height w).natAbs ≤ w.length := by omega
  exact Nat.mul_le_mul le le

theorem score_zero (w : List Sign) : score w = 0 ↔ w.count .pos = w.count .neg := by
  rw [score, Nat.mul_eq_zero, or_self, Int.natAbs_eq_zero, height]
  omega

/-- The patch is the long packets and the 16-cell register. The left
background repeats the same padding tile and the right side is blank. -/
theorem backgrounds (w : List Sign) :
    let j := start w.length
    let left := j - ↑(326*packets w.length)
    (∀ i < left, seed w i = (code pad).testBit (19-(left-1-i).toNat%20)) ∧
    (∀ i ≥ j+16, seed w i = false) := by
  have h := Weighted.tails (start w.length) 1 (program w)
  rw [(program_effect w).width] at h
  exact h

private theorem padding (n : Nat) (h : Ready x j 1 []) :
    Ready (run x (12*n)) (j-8*↑n) 1 [] := by
  induction n generalizing x j with
  | zero => simpa [run]
  | succ n ih =>
    have step : Ready (run x 12) (j+12-20) 1 [] := h.pad_extra.next
    have next := ih step
    rw [← run_add] at next
    rwa [show 12*(n+1) = 12+12*n by omega,
      show j-8*↑(n+1) = j+12-20-8*↑n by omega]

/-- After the last packet there is time for exactly m²-h² padding tiles.
Each consumes 12 ticks and moves the register eight cells to the left.
At the scheduled tick this places the register at 20h². -/
theorem checkpoint (w : List Sign) (h : Ready x (start w.length) 1 (program w)) :
    Ready (run x (clock w.length)) (20*↑(score w)) 1 [] := by
  have p := program_effect w
  have completed := execute (program w) 1 h
  rw [p.width, p.state] at completed
  have done := padding (w.length*w.length-score w) completed
  have time := p.time
  have bound := score_le w
  rw [← run_add, show duration (program w) 1+12*(w.length*w.length-score w) =
    clock w.length by unfold clock; omega,
    show start w.length+↑(duration (program w) 1)-↑(326*packets w.length)-
      8*↑(w.length*w.length-score w) = 20*↑(score w) by unfold start; omega] at done
  exact done

/-- If the score is zero, site 14 reads the register. Otherwise it reads
the same offset of a padding tile. The two bits are opposite. -/
theorem sample (w : List Sign) (h : Ready x (start w.length) 1 (program w)) :
    run x (clock w.length) 14 = false ↔ w.count .pos = w.count .neg := by
  have at_time := checkpoint w h
  rw [← score_zero]
  by_cases zero : score w = 0
  · rw [zero] at at_time
    have low : run x (clock w.length) (20*↑(0:Nat)+14) = false :=
      (at_time.reg 14 (by decide)).symm.trans (by decide)
    simp [zero, show run x (clock w.length) 14 = false by simpa using low]
  · have high := (at_time.tape (score w-1) 14 (by decide)).symm
    rw [show 20*↑(score w)-20*(↑(score w-1)+1)+↑(14:Nat) = (14:Int) by omega,
      show (code pad).testBit 14 = true by decide] at high
    simp [zero, high]

/-- One fixed physical site, sampled once at a tick depending only on
length, recognizes equal counts on all finite words, including the empty word. -/
theorem counts (w : List Sign) :
    run (seed w) (clock w.length) 14 = false ↔ w.count .pos = w.count .neg :=
  sample w (initialized _ _ _)

end Rule30.Square
