import Rule30.PortWriteSeed
import Rule30.WatchHeadBoundary

/-!
Every previously written record remains readable. A snapshot
contains a suffix evolving as a closed right-moving memory. The
inverse reads no program cells and knows no gate values. In
addition, every finite such suffix returns literally on a clock.
-/
namespace Rule30.PortWrite

def limit (v : Bits) (m : Nat) := ∀ i≥m, v i=false

def flow (v : Bits) : Bits := fun i => localRule (v i) (v (i+1)) (v (i+2))

def coast (v : Bits) : Nat → Bits
  | 0 => v
  | n+1 => flow (coast v n)

def capture (v : Bits) (i : Nat) : Nat → Bool × Bool
  | 0 => (false,false)
  | n+1 => Commands.pull (v i) (capture v (i+1) n)

def invert (v : Bits) (m : Nat) : Bits := fun i => (capture v i (m-i)).1

def decode (v : Bits) (m : Nat) : Nat → Bits
  | 0 => v
  | t+1 => decode (invert v m) m t

variable {v : Bits} {m : Nat}

theorem limit.flowing (h : limit v m) : limit (flow v) m := by
  intro i hi
  rw [flow,h _ hi,h _ (by omega),h _ (by omega)]
  rfl

theorem limit.coasting (h : limit v m) (t : Nat) : limit (coast v t) m := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih.flowing


theorem limit.reconstruct (h : limit v m) (i n : Nat) (b : m≤i+n) :
    capture (flow v) i n = (v i,v (i+1)) := by
  induction n generalizing i with
  | zero => rw [capture,h i (by omega),h (i+1) (by omega)]
  | succ n ih =>
    rw [capture,ih (i+1) (by omega),flow,Commands.pull]
    simp [localRule,Bool.xor_assoc]

theorem limit.inverse (h : limit v m) : invert (flow v) m=v := by
  funext i
  exact congrArg Prod.fst (h.reconstruct i (m-i) (by omega))

theorem limit.restored (h : limit v m) (t : Nat) : decode (coast v t) m t=v := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [coast,decode,(h.coasting t).inverse,ih]

theorem context (x : Row) (t s : Nat) :
    suffix (read (move x t s)) (s+t) = coast (read x) t := by
  induction t with
  | zero =>
    funext i
    rw [suffix,read,move,coast,run,read]
    congr 1
    omega
  | succ t ih =>
    rw [coast,← ih]
    funext i
    simp only [suffix,read,move,run,step,flow]
    congr 2 <;> omega

theorem stored (cs : List Card) (v : Bits) :
    suffix (applyCards cs v) (extent cs+ticks cs) = coast v (ticks cs) := by
  rw [← execute,context,seed,loaded]

theorem limit.written (h : limit v m) (cs : List Card) :
    limit (applyCards cs v) (m+(extent cs+ticks cs)) := by
  intro i hi
  have a := congrFun (stored cs v) (i-(extent cs+ticks cs))
  rw [suffix,Nat.add_sub_of_le (by omega),(h.coasting _) _ (by omega)] at a
  exact a

theorem appended (a b : List Card) (v : Bits) :
    applyCards (a++b) v=applyCards b (applyCards a v) := by
  induction a generalizing v with
  | nil => rfl
  | cons c a ih => exact ih (c.update v)

/-- Recover a complete earlier row of data by using only the input
bound, the two displacements, and one final memory snapshot. -/
theorem limit.retrieve (h : limit v m) (a b : List Card) :
    decode (suffix (applyCards (a++b) v) (extent b+ticks b))
      (m+(extent a+ticks a)) (ticks b)=applyCards a v := by
  rw [appended,stored,(h.written a).restored]

end Rule30.PortWrite
