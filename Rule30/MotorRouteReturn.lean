import Rule30.MotorRouteData

/-! The NAND at the fourth return affects the next decision made after
the eighth return. The number of full restores is either eight or ten. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop.Route

set_option exponentiation.threshold 512

private def steps (v : Nat) : Nat → Bool
  | 0 => true
  | n+1 => enabled v && steps (payload v) n

private theorem scheduled {v n : Nat} (h : steps v n=true) : runs v n := by
  induction n generalizing v with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [steps,Bool.and_eq_true] at h
    intro i hi
    cases i with
    | zero => exact h.1
    | succ i => exact ih h.2 i (by omega)

private theorem guard {i n v w : Nat} (lt : 12+24*i≤n) (h : v%2^n=w%2^n) :
    enabled (state v i)=enabled (state w i) :=
  enabled_low (state_low i (Triple.low _ lt h))

theorem first (a b x y : Bool) (u : Nat) :
    runs (input a b x y u) 4 := by
  have ok : steps (input a b x y 0) 4=true := by
    cases a <;> cases b <;> cases x <;> cases y <;> decide +kernel
  intro i hi
  rw [guard (i:=i) (by omega) (input_low a b x y u)]
  exact scheduled ok i hi

set_option maxHeartbeats 1600000 in
theorem further (a b x y e : Bool) (u : Nat) :
    runs (stored a b x y e u) (extra a b e) ∧
      enabled (state (stored a b x y e u) (extra a b e))=false := by
  have ok : steps (stored a b x y e 0) (extra a b e)=true ∧
      enabled (state (stored a b x y e 0) (extra a b e))=false := by
    cases a <;> cases b <;> cases x <;> cases y <;> cases e <;> decide +kernel
  have bound : extra a b e ≤ 6 := by unfold extra;split <;> decide
  have low := stored_low a b x y e u
  constructor
  · intro i hi
    rw [guard (i:=i) (by omega) low]
    exact scheduled ok.1 i hi
  rw [guard (i:=extra a b e) (by omega) low,ok.2]

theorem four_again (a b x y e : Bool) (u : Nat) :
    runs (stored a b x y e u) 4 := by
  intro i hi
  exact (further a b x y e u).1 i (by unfold extra;split <;> omega)

theorem ninth (a b x y e : Bool) (u : Nat) :
    enabled (state (stored a b x y e u) 4)=((a && b) ^^ e) := by
  obtain ⟨pre,last⟩ := further a b x y e u
  cases h : ((a && b) ^^ e) with
  | false => rwa [extra,h] at last
  | true => exact pre 4 (by rw [extra,h];decide)

end Rule30.Quick.Seven.Library.Steer.Motor.Loop.Route
