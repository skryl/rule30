import Rule30.PentaTollSwiftWakeRulerDelay

/-!
The jumping path has infinitely many ordered visits to every finite
array. These dates are witnesses within the full schedule, which may
contain additional repetitions. A path advancing at most one site per
tick cannot keep returning to two different fixed lags indefinitely.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate
set_option Elab.async false
set_option maxHeartbeats 1600000

def epoch (n m : Nat) := 2^(12*n)*m
def visit (n m i : Nat) := epoch n m+whenAt i

variable {i j n : Nat} {w : List Inputs} {p : Inputs}

theorem scheduled (a : i<n) (m : Nat) :
    ∃ q,visit n m i=date (depth i) q := by
  let d := 12*n-depth i-1
  have b : 12*n=depth i+(1+d) := by unfold d depth;omega
  have e : 2^(12*n)=2^(depth i)*(2*2^d) := by
    conv => lhs; rw [b,Nat.pow_add,Nat.pow_add,Nat.pow_one]
  refine ⟨2^d*m,?_⟩
  rw [visit,epoch,whenAt,date,e,Nat.mul_assoc,Nat.mul_assoc 2,Nat.mul_add,
    Nat.mul_one,Nat.add_assoc]

theorem ordered (a : i<j) (n m : Nat) : visit n m i<visit n m j :=
  Nat.add_lt_add_left (increasing a) _

theorem endsBefore (a : i<n) (m : Nat) : visit n m i<epoch n (m+1) := by
  have l : 2^(depth i+1)≤2^(12*n) :=
    Nat.pow_le_pow_right (by decide) (by unfold depth;omega)
  have d : 2<2^(depth i) := Nat.lt_trans (by unfold depth;omega) Nat.lt_two_pow_self
  rw [Nat.pow_succ] at l
  rw [visit,epoch,epoch,whenAt,Nat.mul_succ]
  omega

theorem reusable (h : w[i]?=some p) (m : Nat) :
    signal w (visit w.length m i) ↔ p.out=true := by
  obtain ⟨q,a⟩ := scheduled (existsAt h) m
  rw [a,reading h]

theorem growth (f : Nat → Int) (speed : ∀ t,f (t+1)≤f t+1)
    {l r : Nat} (a : l≤r) : (↑l:Int)-f l≤↑r-f r := by
  induction a with
  | refl => exact Int.le_refl _
  | @step t _ ih => have v : f t.succ ≤ f t+1 := speed t;omega

theorem noRevisit (f : Nat → Int) (speed : ∀ t,f (t+1)≤f t+1)
    {a b : Int} (l : a<b) (r : Nat) (h : (↑r:Int)-f r=b)
    (s : Nat) (u : r≤s) : (↑s:Int)-f s≠a := by
  have := growth f speed u
  omega

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate
