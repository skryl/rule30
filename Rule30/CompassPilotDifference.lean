import Rule30.CompassPilotMinimal

/-!
Binary differences. For a trace that complements after 2^k
steps, the 2^k-th difference is identically one.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Pilot

abbrev Trace := Nat → Bool

def delta (x : Trace) : Trace := fun t => x t ^^ x (t+1)

def difference : Nat → Trace → Trace
  | 0, x => x
  | n+1, x => difference n (delta x)

def Anti (x : Trace) (k : Nat) := ∀ t, x (t+2^k)=(!x t)

theorem plus (n m : Nat) (x : Trace) :
    difference (n+m) x=difference n (difference m x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => exact ih (delta x)

theorem doubled (k : Nat) (x : Trace) (t : Nat) :
    difference (2^k) x t=(x t ^^ x (t+2^k)) := by
  induction k generalizing x t with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_two,plus,ih,ih,ih,Nat.add_assoc]
    exact (by decide : ∀ a b c : Bool, ((a ^^ b) ^^ (b ^^ c))=(a ^^ c)) _ _ _

theorem top {x : Trace} {k : Nat} (h : Anti x k) (t : Nat) :
    difference (2^k) x t=true := by rw [doubled,h];simp

theorem bitAnti (k : Nat) : Anti (fun n => n.testBit k) k := by
  intro t
  rw [Nat.add_comm]
  exact Nat.testBit_two_pow_add_eq _ _

theorem equal {x y : Trace} (h : delta x=delta y) (a : x 0=y 0) : x=y := by
  funext t
  induction t with
  | zero => exact a
  | succ t ih =>
    have z := congrFun h t
    rw [delta,delta,ih] at z
    exact (by decide : ∀ a b c : Bool, (a ^^ b)=(a ^^ c) → b=c) _ _ _ z

end Rule30.Rotor.Front.Pair.Compass.Pilot
