import Rule30.NorWriters

/-!
Each command is read indefinitely at its original right-moving
address. The two writer outputs contribute by XOR. All earlier and
later addresses may have been changed independently. The proof
transports the XOR back to either reader phase, then uses the
period of a finite right-moving strip for arbitrarily late reads.
-/
namespace Rule30.NorStream
open Counter Pulse NorSweep BlockReturn Writeback Section

namespace Section

def evolve (w : Nat) : Nat → Nat
  | 0 => w
  | k+1 => next (evolve w k)

theorem Covers.after {x : Row} {t w n : Nat} (h : Covers n x t w) (k : Nat) :
    Covers n (cell x k) (t+k) (evolve w k) := by
  induction k with
  | zero =>
    rw [show cell x 0 = x by funext i;rw [Pulse.start]]
    exact h
  | succ k ih =>
    rw [step_rows,← Nat.add_assoc,evolve]
    exact ih.step

/-- Flip the combined diagnostic bit at the earlier reader phase. -/
def trial (x y c : Bool) :=
  evolve (alter (packed x y (phase c)) (14+2*phase c) (x ^^ y)) (10-phase c)

theorem ends (x y c : Bool) :
    (trial x y c).testBit 33 = true ∧ (trial x y c).testBit 34 = !(x ^^ y) := by
  decide +revert +kernel

end Section

/-- A reference row used only in the proof. -/
def reference (a b : Choices) (i : Nat) (c : Bool) :=
  toggle (trace a b (epoch i+phase c)) (site i) (word a b i)

theorem reference_gate (a b : Choices) (i : Nat) (c : Bool) :
    Gate (reference a b i c) (site i) (c ^^ word a b i) false := by
  have g := incoming a b i c
  constructor
  · rw [reference,toggle,if_neg (by omega),g.high]
  · rw [reference,toggle,if_pos rfl,g.op]
  rw [reference,toggle,if_neg (by omega),g.data]

theorem reference_blank (a b : Choices) (i : Nat) (c : Bool) :
    Blank (reference a b i c) (0:Nat) := by
  intro j hj
  have := site_neg i
  rw [reference,toggle,if_neg (by omega),blank _ _ _ _ hj]

/-- At local tick 10 the reference run coincides with the physical
one on the entire half-line starting at the reader marker. -/
theorem match_at_ten (a b : Choices) (i : Nat) (c : Bool) :
    Above (site i-1) (trace a b (epoch i+10)) (cell (reference a b i c) (10-phase c)) := by
  have le := phase_le c
  have eq : epoch i+phase c+(10-phase c) = epoch i+10 := by omega
  have tr : Covers 36 (cell (reference a b i c) (10-phase c)) (epoch i+10)
      (trial (a i) (b i) c) := by
    have h := tracks a b i (phase c) (by omega)
    have flip := h.toggle (site i) (14+2*phase c) (word a b i) (by unfold site epoch;omega)
    have final := flip.after (10-phase c)
    rw [eq] at final
    exact final
  intro j hj
  have g := (second_read a b i).1
  by_cases high : site i+1 ≤ j
  · have untouched : Above (site i+1) (trace a b (epoch i+phase c)) (reference a b i c) :=
      fun k hk => (if_neg (by omega)).symm
    have right_side := right a b i (epoch i+phase c) (10-phase c) (by omega)
    rw [eq] at right_side
    exact (right_side j high).trans (untouched.after _ j high)
  rcases show j=site i-1 ∨ j=site i by omega with rfl|rfl
  · rw [g.high,tr.at_bit _ 33 (by unfold site epoch;omega) (by decide),(ends _ _ _).1]
  rw [g.op,tr.at_bit _ 34 (by unfold site epoch;omega) (by decide),(ends _ _ _).2]
  rfl

theorem future (a b : Choices) (i : Nat) (c : Bool) (t : Nat) (large : 10 ≤ t) :
    Above (site i-1) (trace a b (epoch i+t)) (cell (reference a b i c) (t-phase c)) := by
  have le := phase_le c
  have h := (match_at_ten a b i c).after (t-10)
  rw [← step_rows,show 10-phase c+(t-10)=t-phase c by omega] at h
  have u := untouched a b i (t-10)
  rw [show epoch i+10+(t-10)=epoch i+t by omega] at u
  exact fun j hj => (u _ hj).trans (h _ hj)

/-- A common period for all states of the strip from site i−1
through the blank right tail. -/
def period (i : Nat) := delay 0 (85+32*i)

theorem period_pos (i : Nat) : 10 ≤ period i := by
  have := Nat.lt_two_pow_self (n:=0+(85+32*i))
  unfold period delay
  omega

theorem periodic_at {x : Row} (h : Blank x (0:Nat)) (i r : Nat) :
    Above (site i-1) (cell x (r*period i)) x := by
  intro j hj
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul,period,periodic h _ _ _ (by unfold site at hj;omega)]
    exact ih

/-- On each phase the entire strip is restored with exactly the
command replaced by its XOR with the two earlier output flips. -/
theorem restored (a b : Choices) (i : Nat) (c : Bool) (r : Nat) (hr : 0 < r) :
    Above (site i-1) (trace a b (epoch i+phase c+r*period i)) (reference a b i c) := by
  have enough : 10 ≤ r*period i := Nat.le_trans (period_pos i) (Nat.le_mul_of_pos_left _ hr)
  have h := future a b i c (phase c+r*period i) (by omega)
  rw [← Nat.add_assoc,Nat.add_sub_cancel_left] at h
  exact fun j hj => (h _ hj).trans (periodic_at (reference_blank a b i c) i r _ hj)

/-- All reader inputs and the answer are literal sites. The
arbitrary intervention sequences a,b have no effect here except at
their own index i. -/
theorem reread (a b : Choices) (i : Nat) (c : Bool) (r : Nat) (hr : 0 < r) :
    let t := epoch i+phase c+r*period i
    Gate (trace a b t) (site i) (c ^^ word a b i) false ∧
      trace a b (t+1) (site i-1) = !(c ^^ word a b i) := by
  intro t
  have gate := (reference_gate a b i c).agree (restored a b i c r hr)
  refine ⟨gate,?_⟩
  have far : 10 ≤ r*period i := Nat.le_trans (period_pos i) (Nat.le_mul_of_pos_left _ hr)
  have order : epoch i+10 ≤ t := by unfold t;omega
  have h := untouched a b i (t-(epoch i+10))
  have next := untouched a b i (t-(epoch i+10)+1)
  rw [← Nat.add_assoc,Nat.add_sub_of_le order,step_rows] at next
  rw [Nat.add_sub_of_le order] at h
  rw [next _ (Int.le_refl _),← h.after 1 _ (Int.le_refl _),gate.result]
  simp [nor]

end Rule30.NorStream
