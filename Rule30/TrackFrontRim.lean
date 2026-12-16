import Rule30.CouplerCellReplay
import Rule30.CouplerCompactWitness

namespace Rule30.TrackFront.Rim
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short crop)
open Center (word_bit)
open Coupler.Wicket.Compact (two)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 600000

variable {x : Row} {a : Int} {k n t v w z : Nat}

/-! Return bounds for the two launch phases of the compact width-198
chart. Start with 44 of its eastern cells and four unknown neighbors.
During the first 22 ticks drop one cell on the west and allow a new
unconstrained bit on the east at each tick. -/

def advance (n v : Nat) := (v ^^^ (v/2 ||| (v/2)/2)) % 2^n

theorem tick (x : Row) (a : Int) (n : Nat) :
    word (step x) (a+1) n = advance n (word x a (n+2)) := by
  rw [advance,Center.Masks.word_next,← Center.Reverse.tail x a (n+1)]
  unfold Center.driven
  conv =>
    lhs
    lhs
    lhs
    rw [Center.Reverse.tail,← Center.Reverse.word]

theorem slice (x : Row) (a : Int) (l : k+n≤t) :
    word x (a+↑k) n = (word x a t >>> k) % 2^n := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow]
  by_cases g : j<n
  · rw [word_bit _ _ g,decide_eq_true g,Bool.true_and,Nat.testBit_shiftRight,
      word_bit _ _ (by omega)]
    congr 1; omega
  rw [decide_eq_false g,Bool.false_and,Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (short ..) (Nat.pow_le_pow_right (by decide) (by omega)))]

def unique : List Nat → List Nat
  | [] => []
  | s::ss => let l := unique ss; if s ∈ l then l else s::l

theorem retain {l : List Nat} (h : w ∈ l) : w ∈ unique l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [unique]
    split <;> rcases List.mem_cons.mp h with rfl|u <;> simp [*,ih]

def pool (z : Nat) : Nat → List Nat
  | 0 => (List.range 16).map (fun i => z + 2^44*i)
  | t+1 => unique ((pool z t).flatMap fun w =>
       [advance (47-t) w, advance (47-t) (w+2^(48-t))])

def tailBits (p : Nat) := (two p >>> 154)%2^44

def fails (p n : Nat) := (pool (tailBits p) 22).all
    fun w => w%2^n != (two p >>> 176)%2^n

set_option maxHeartbeats 3000000 in
theorem first : fails 0 16 = true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem other : fails 11 21 = true := by decide +kernel

end Rule30.TrackFront.Rim
