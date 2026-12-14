import Rule30.CompassQueueAlarmCode

/-!
A finite certificate for one million phases at the right edge. A bit
of column n is the value on the right-moving diagonal starting at 6−n.
The column generator is untrusted. We verify both the initial bits and
the cyclic Rule 30 equations, including the wrap at the last tick.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Alarm
open Plan.Packed (ones)
open Ruler (frame)

def period : Nat := 2^20
theorem positive : 0<period := by decide

/-- Rotate a bit vector to read the value n ticks later. -/
def roll (n x : Nat) :=
  ((x &&& ones period) >>> (n%period)) |||
    ((x <<< (period-(n%period))) &&& ones period)

theorem roll_bit (n x : Nat) {i : Nat} (hi : i<period) :
    (roll n x).testBit i = x.testBit ((n+i)%period) := by
  have h := Nat.mod_lt n positive
  rw [roll,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_and,Nat.testBit_and,
    Nat.testBit_shiftLeft,Plan.Packed.ones_bit,Plan.Packed.ones_bit,decide_eq_true hi,
    Bool.and_true,←Nat.mod_add_mod n period i]
  by_cases e : n%period+i<period
  · rw [decide_eq_true e,decide_eq_false (show ¬i≥period-n%period by omega),
      Nat.mod_eq_of_lt e]
    simp
  rw [decide_eq_false e,decide_eq_true (show i≥period-n%period by omega),
    Nat.mod_eq_sub_mod (show n%period+i≥period by omega),Nat.mod_eq_of_lt (show n%period+i-period<period by omega),
    show i-(period-n%period)=n%period+i-period by omega]
  simp

/-- Generate a candidate column by XOR prefix sums. -/
def integrate (m x : Nat) : Nat → Nat
  | 0 => x &&& m
  | d+1 =>
    let y := integrate m x d
    (y ^^^ (y <<< (2^d))) &&& m

/-- Repeat a 65536-bit period sixteen times to reduce kernel cost. -/
def spread (x : Nat) : Nat :=
  let a := x ||| (x <<< 65536)
  let b := a ||| (a <<< 131072)
  let c := b ||| (b <<< 262144)
  c ||| (c <<< 524288)

def extend (j x : Nat) :=
  if j < 39 then spread (integrate (ones 65536) x 16)
  else integrate (ones period) x 20

def col : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | j+3 =>
    extend j (((col (j+2) ||| col (j+1)) <<< 1) ||| (if j<4 then 1 else 0))

def sound (j : Nat) :=
  ((col (j+3)).testBit 0 == decide (j < 4)) &&
  (roll 1 (col (j+3)) == (col (j+3) ^^^ (col (j+2) ||| col (j+1))))

def good : Nat → Bool
  | 0 => true
  | k+1 => sound k && good k

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem check : good 47 = true := by decide +kernel

theorem equation (j : Nat) (hj : j<47) :
    (col (j+3)).testBit 0 = decide (j<4) ∧
    roll 1 (col (j+3)) = (col (j+3) ^^^ (col (j+2) ||| col (j+1))) := by
  have every (n : Nat) (h : good n=true) (hj : j<n) : sound j=true := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [good,Bool.and_eq_true] at h
      by_cases e : j=n
      · exact e.symm ▸ h.1
      exact ih h.2 (by omega)
  simpa [sound] using every 47 check hj

private theorem tick (t : Nat) (i : Int) :
    frame seed (t+1) i =
      (frame seed t i ^^ (frame seed t (i+1) || frame seed t (i+2))) := by
  simp only [frame,run,Rule30.step,localRule]
  rw [show i+↑(t+1)-1=i+↑t by omega,show i+↑(t+1)+1=i+2+↑t by omega,
    show i+↑(t+1)=i+1+↑t by omega]

/-- No bound on t. In particular this reads diagonals after any Queue
seed preparation, however far the absolute site lies to the right. -/
theorem col_bit (t n : Nat) (hn : n≤49) :
    frame seed t (6-n) = (col n).testBit (t%period) := by
  induction t generalizing n with
  | zero =>
    rw [Ruler.origin,seed_bit,Nat.zero_mod]
    by_cases lo : n<3
    · rcases show n=0 ∨ n=1 ∨ n=2 by omega with rfl|rfl|rfl <;> decide
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 3≤n by omega)
    rw [Nat.add_comm 3 j,(equation j (by omega)).1]
    simp only [show (0≤(6:Int)-↑(j+3) ∧ (6:Int)-↑(j+3)≤3) ↔ j<4 by omega]
  | succ t ih =>
    by_cases lo : n<3
    · have a : ∀ j>(3:Int),seed j=false := by
        intro j hj
        rw [seed_bit,decide_eq_false (by omega)]
      rw [(Pulse.dark a t.succ).2 _ (by omega)]
      rcases show n=0 ∨ n=1 ∨ n=2 by omega with rfl|rfl|rfl <;> simp [col]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 3≤n by omega)
    rw [Nat.add_comm 3 j,tick,show (6:Int)-↑(j+3)+1=6-↑(j+2) by omega,
      show (6:Int)-↑(j+3)+2=6-↑(j+1) by omega,
      ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    have e := congrArg (fun z => Nat.testBit z (t%period)) (equation j (by omega)).2
    dsimp only at e
    rw [roll_bit _ _ (Nat.mod_lt t positive),Nat.add_mod_mod,Nat.add_comm 1 t,
      Nat.testBit_xor,Nat.testBit_or] at e
    exact e.symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Alarm
