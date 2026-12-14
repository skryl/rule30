import Rule30.NorStream

/-!
A 36-bit left-moving section repeats every 16 ticks under all
four diagnostic choices in a writer epoch. A command occupying
right-moving address j lies at left-moving offset 14+2k in local
tick k. The later gates use those same right-moving addresses.
-/
namespace Rule30.NorStream
open Counter Pulse NorSweep BlockReturn Writeback Plan.Packed

namespace Section

/-- A packed left-moving row. Coordinates below zero are blank. -/
def point (w : Nat) (d : Int) := decide (0 ≤ d) && w.testBit d.toNat

def next (w : Nat) := (w <<< 2) ^^^ ((w <<< 1) ||| w)

def alter (w k : Nat) (e : Bool) := if e then w ^^^ 2^k else w

private theorem shifted (w m : Nat) (d : Int) :
    point (w <<< m) d = point w (d-m) := by
  by_cases ge : (m:Int) ≤ d
  · simp [point,Nat.testBit_shiftLeft,show m ≤ d.toNat by omega,show 0 ≤ d by omega,
      show 0 ≤ d-m by omega,show (d-m).toNat=d.toNat-m by omega]
  by_cases neg : d < 0
  · simp [point,show ¬ 0 ≤ d by omega,show ¬ 0 ≤ d-m by omega]
  simp [point,Nat.testBit_shiftLeft,show ¬ m ≤ d.toNat by omega,show ¬ 0 ≤ d-m by omega]

private theorem next_bit (w : Nat) (d : Int) :
    point (next w) d = (point w (d-2) ^^ (point w (d-1) || point w d)) := by
  rw [show d-2 = d-↑(2:Nat) by omega,← shifted,show d-1 = d-↑(1:Nat) by omega,← shifted]
  by_cases neg : d < 0
  · simp [point,show ¬ 0 ≤ d by omega]
  simp [point,next,Nat.testBit_xor,Nat.testBit_or,show 0 ≤ d by omega]

private theorem alter_bit (w k : Nat) (e : Bool) (d : Int) :
    point (alter w k e) d = if d=k then point w d ^^ e else point w d := by
  cases e with
  | false => simp [alter]
  | true =>
    by_cases equal : d = k
    · rw [equal]
      simp [point,alter,Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases neg : d < 0
    · simp [point,equal,show ¬ 0 ≤ d by omega]
    simp [alter,point,Nat.testBit_xor,Nat.testBit_two_pow,equal,show k ≠ d.toNat by omega]

/-- The low n cells of the left-moving word and the blank
half-line are represented exactly. -/
def Covers (n : Nat) (x : Row) (t w : Nat) :=
  ∀ j : Int, j+2*(t:Int) < n → x j = point w (j+2*t)

variable {x : Row} {t w v n : Nat}

theorem Covers.step (h : Covers n x t w) : Covers n (cell x 1) (t+1) (next w) := by
  intro j hj
  rw [tick,Pulse.start,Pulse.start,Pulse.start,next_bit,h j (by omega),h _ (by omega),
    h _ (by omega)]
  rw [show j+2*↑(t+1:Nat)-2 = j+2*t by omega,
    show j+2*↑(t+1:Nat)-1 = j+1+2*t by omega,
    show j+2*↑(t+1:Nat) = j+2+2*t by omega]

theorem Covers.toggle (h : Covers n x t w) (j : Int) (k : Nat) (e : Bool)
    (eq : j+2*t=k) : Covers n (NorStream.toggle x j e) t (alter w k e) := by
  intro l hl
  rw [NorStream.toggle,h l hl,alter_bit]
  simp [show (l+2*(t:Int)=k) ↔ l=j by omega]

theorem Covers.reword (h : Covers n x t w) (e : w &&& ones n = v &&& ones n) :
    Covers n x t v := by
  intro j hj
  rw [h j hj]
  by_cases neg : j+2*(t:Int) < 0
  · simp [point,show ¬ 0 ≤ j+2*(t:Int) by omega]
  have q := congrArg (fun n => n.testBit (j+2*t).toNat) e
  simp [Nat.testBit_and,show (j+2*t).toNat < n by omega] at q
  simp only [point,q]

theorem Covers.at_bit (h : Covers n x t w) (j : Int) (k : Nat) (eq : j+2*t=k)
    (le : k < n) : x j = w.testBit k := by
  rw [h _ (by omega),eq]
  simp [point]

def packed (a b : Bool) : Nat → Nat
  | 0 => orbit 49
  | k+1 => alter (next (packed a b k)) (14+2*(k+1)) (test a b (k+1))

theorem closes (a b : Bool) : packed a b 16 &&& ones 36 = orbit 49 &&& ones 36 := by
  decide +revert +kernel

theorem begins (n t : Nat) : Covers n (cell one t) t (orbit t) := by
  intro j _
  change run one t _ = _
  rw [show j+↑t = j+2*↑t-↑t by omega]
  change Carrier.ray one t _ = _
  generalize j+2*↑t = d
  by_cases neg : d < 0
  · rw [(root.after _).blank _ neg]
    simp [point,show ¬ 0 ≤ d by omega]
  rw [point,decide_eq_true (by omega),Bool.true_and]
  exact (show read t d.toNat = Carrier.ray one t d by
    rw [read_eq,Int.toNat_of_nonneg (by omega)]).symm

theorem entry (a b : Choices) :
    Covers 36 (trace a b (epoch 0)) (epoch 0) (orbit 49) := by
  rw [show epoch 0 = 49 by rfl,initial _ _ _ (Nat.le_refl _)]
  exact begins _ _

theorem follow {a b : Choices} {i : Nat}
    (h : Covers 36 (trace a b (epoch i)) (epoch i) (orbit 49))
    (k : Nat) (le : k ≤ 16) :
    Covers 36 (trace a b (epoch i+k)) (epoch i+k) (packed (a i) (b i) k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [← Nat.add_assoc,local_step _ _ _ _ le,packed]
    exact (ih (by omega)).step.toggle _ _ _ (by unfold site epoch;omega)

theorem tracks (a b : Choices) (i k : Nat) (le : k ≤ 16) :
    Covers 36 (trace a b (epoch i+k)) (epoch i+k) (packed (a i) (b i) k) := by
  apply follow _ k le
  induction i with
  | zero => exact entry _ _
  | succ i ih =>
    rw [epoch_add]
    exact (follow ih 16 (Nat.le_refl _)).reword (closes _ _)

/-- d=0,1,2,3 are the marker, command, operand, and last
writer input in that order. -/
def sample (a b : Bool) (k d : Nat) :=
  (packed a b k).testBit (13+2*k+d)

theorem physical (a b : Choices) (i : Nat) {k d : Nat} (le : 13+2*k+d ≤ 35) :
    trace a b (epoch i+k) (site i-1+d) = sample (a i) (b i) k d :=
  (tracks _ _ _ _ (by omega)).at_bit _ _ (by unfold site epoch;omega) (by omega)

end Section
end Rule30.NorStream
