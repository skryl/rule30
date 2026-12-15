import Rule30.CompassGrowthCounterRatesPath

/-!
Both transfers take four ticks. Both withdrawals take three,
and every second withdrawal refunds one X on the next tick.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates

def rate (b : Bool) := if b then 3 else 1
def group (first : Bool) := Phase.drain (if first then .first else .even)

variable (b : Bool) (x y : Nat)

theorem sendOne :
    Path (config .send b (x+1) y) (passes 4) (config .send b x (y+rate b)) := by
  cases b <;>
    exact .tick (by intro h;cases h) rfl rfl
      (.tick (by intro h;cases h) rfl rfl
      (.tick (by intro h;cases h) rfl rfl
      (.tick (by intro h;cases h) rfl rfl (.done _))))

theorem turn : Path (config .send b 0 y) [flip,flip] (config (group true) b 0 y) := by
  cases b <;>
    exact .tick (by intro h;cases h) rfl rfl
      (.tick (by intro h;cases h) rfl rfl (.done _))

theorem takeOne (first : Bool) :
    Path (config (group first) b x (rate b*(y+1))) (passes 3)
      (config (.drain .odd) b x (rate b*y)) := by
  rw [Nat.mul_succ]
  cases first <;> cases b <;>
    exact .tick (by intro h;cases h) rfl rfl
      (.tick (by intro h;cases h) rfl rfl
      (.tick (by intro h;cases h) rfl rfl (.done _)))

theorem payOne :
    Path (config (.drain .odd) b x (rate b*(y+1))) (passes 4)
      (config (group false) b (x+1) (rate b*y)) := by
  rw [Nat.mul_succ]
  cases b <;>
    exact .tick (by intro h;cases h) rfl rfl
      (.tick (by intro h;cases h) rfl rfl
      (.tick (by intro h;cases h) rfl rfl
      (.tick (by intro h;cases h) rfl rfl (.done _))))

theorem oddExit :
    Path (config (.drain .odd) b x 0) [flip] (config .send (!b) x 0) := by
  cases b <;> exact .tick (by intro h;cases h) rfl rfl (.done _)

theorem evenExit :
    Path (config (group false) b x 0) [flip,flip] (config .send b x 0) := by
  cases b <;>
    exact .tick (by intro h;cases h) rfl rfl
      (.tick (by intro h;cases h) rfl rfl (.done _))

theorem emptyExit :
    Path (config (group true) b x 0) [flip,flip] (final b x) := by
  cases b <;>
    exact .tick (by intro h;cases h) rfl rfl
      (.tick (by intro h;cases h) rfl rfl (.done _))

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates
