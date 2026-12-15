import Rule30.TwoReachMarkerCore

/-!
A bit in the same eight-cell packet chooses the earlier or later
of two zeros. No change to the two incoming operands is needed.
A successful release is permanent at the group strobes.
-/
namespace Rule30.Two.Reach.Marker
open Feedback.Five (State eval packet compose)
open Feedback.Five.Serial (words)

def limit (late : Bool) (x y : Nat) := if late then max x y else min x y
def ready (late : Bool) (x y n : Nat) := decide (limit late x y<n)
def verdict (late : Bool) (x y : Nat) := late ^^ decide (y<x)

theorem early (x y n : Nat) :
    eval (moves x y n) (pack true false)=
      if min x y<n then pack true (decide (y<x)) else 2 := by
  rw [split,compose,seen]
  by_cases a : n≤x
  · rw [trace,if_pos a]
    by_cases b : n≤y
    · rw [if_pos b,if_neg (by omega)];rfl
    rw [if_neg b,if_pos (by omega),decide_eq_true (by omega)];rfl
  rw [trace,if_neg a,if_pos (show min x y<n by omega)]
  by_cases b : n≤y
  · rw [if_pos b,decide_eq_false (by omega)];rfl
  rw [if_neg b,flip]
  cases decide (y<x) <;> rfl

theorem late (x y n : Nat) :
    eval (moves x y n) (pack true true)=
      if max x y<n then pack true (!decide (y<x)) else if min x y<n then 2 else 0 := by
  rw [split,compose,seen]
  by_cases a : n≤x
  · rw [trace,if_pos a,if_neg (show ¬max x y<n by omega)]
    by_cases b : n≤y
    · rw [if_pos b,if_neg (by omega)];rfl
    rw [if_neg b,if_pos (by omega)];rfl
  rw [trace,if_neg a]
  by_cases b : n≤y
  · rw [if_pos b,if_neg (by omega),if_pos (by omega)];rfl
  rw [if_neg b,if_pos (by omega),flip]
  cases decide (y<x) <;> rfl

def level (v : Bool) (x y n : Nat) :=
  if limit v x y<n then pack true (verdict v x y)
  else if v && decide (n≤min x y) then 0 else 2

theorem counter (x y n : Nat) (v : Bool) :
    eval (moves x y n) (pack true v)=level v x y n := by
  cases v
  · rw [early]
    simp [level,limit,verdict]
  rw [late]
  simp [level,limit,verdict]
  split <;> rename_i h <;> try rfl
  split <;> split <;> first | rfl | omega

theorem physical (v : Bool) (x y n : Nat) :
    let p := packet (level v x y n)
    p.testBit 7=ready v x y n ∧ (p.testBit 7=true → p.testBit 4=verdict v x y) := by
  unfold level ready
  dsimp only
  split
  · rw [decide_eq_true (by assumption)]
    exact ⟨(sites _ _).1,fun _ => (sites _ _).2⟩
  rw [decide_eq_false (show ¬limit v x y<n by assumption)]
  split <;> simp [packet,show Nat.testBit 78 7=false by decide,show Nat.testBit 26 7=false by decide]

/-- A single raw cell can switch the selected zero time. -/
theorem header (v : Bool) : eval [false,true] (pack v true)=pack true v := by
  cases v <;> rfl

theorem switch (v : Bool) :
    packet (pack v true) ^^^ 2^7=packet (pack (!v) true) := by
  cases v <;> decide +kernel

end Rule30.Two.Reach.Marker
