import Rule30.TransitSamples

/-!
A three-state process driven by one fresh coin at each step has
exactly the period-doubling distribution of a uniformly chosen
controlled action with zero clock residue. The initial tape is fixed
throughout. The comparison uses counts alone.
-/
namespace Rule30.Controlled.Exact.Lift
open Arithmetic Codes

inductive Phase
  | clear
  | one
  | blocked
  deriving DecidableEq, Repr

def Phase.allowed : Phase → Bool
  | .blocked => false
  | _ => true

def Phase.advance : Phase → Bool → Phase
  | .clear, false => .clear
  | .clear, true => .one
  | .one, false => .clear
  | .one, true => .blocked
  | .blocked, false => .one
  | .blocked, true => .blocked

structure Log where
  phase : Phase
  count : Nat
  decisions : List Bool

def start : Log := ⟨.clear,0,[]⟩

def Log.write (r : Log) (b : Bool) : Log :=
  ⟨r.phase.advance b,r.count+b.toNat,b :: r.decisions⟩

def report (b : Tape) : Nat → Log
  | 0 => start
  | n+1 => (report b n).write (b n)

theorem report_same {a b : Tape} {n : Nat} (e : Agree n a b) :
    report a n = report b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [report,report,e n (by omega),ih (fun _ t => e _ (by omega))]

theorem report_allowed (b : Tape) (n : Nat) :
    (report b n).phase.allowed = openBit b n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rw [report,Log.write,report];cases b 0 <;> rfl
    | n+2 =>
      rw [openBit,← ih n (by omega),report,report,Log.write,Log.write]
      cases (report b n).phase <;> cases b n <;> cases b (n+1) <;> rfl

theorem report_exponent (f : Transform) (x : Tape) (n : Nat) :
    (report (tap f x) n).count = exponent f x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [report,Log.write,exponent,ih]

def trial (a x : Tape) (n : Nat) := report (tap (act0 a) x) n

theorem trial_period (a x : Tape) (n : Nat) :
    period (act0 a) x n = 2^(trial a x n).count := by rw [power,trial,report_exponent]

def score (x : Tape) (n : Nat) (h : Log → Nat) :=
  each (offset n) (fun a => h (trial a x n))

def advance (h : Log → Nat) (r : Log) := coin r.phase.allowed (fun b => h (r.write b))

theorem trial_append (a c x : Tape) (n : Nat) :
    trial (join (offset n) a c) x (n+1) =
      (trial a x n).write (total (act0 a) x n (decode n c)) := by
  rw [trial,report,append_tap,report_same ((append_same n a c).taps (tri0 _) x)]
  rfl

theorem score_step (x : Tape) (n : Nat) (h : Log → Nat) :
    2 * score x (n+1) h = 2^(width n) * score x n (advance h) := by
  rw [score,offset,each_block,score,← each_scale,← each_scale]
  congr 1
  funext a
  simp only [trial_append]
  rw [balanced (tri0 a) x n (fun b => h ((trial a x n).write b))]
  simp only [advance,trial,report_allowed]

def model : Nat → (Log → Nat) → Nat
  | 0, h => h start
  | n+1, h => model n (advance h)

/-- Any statistic of the entire sequence of doubling decisions has
the same average under the mask codes and under n fresh coins. -/
theorem law (x : Tape) (n : Nat) (h : Log → Nat) :
    2^n * score x n h = 2^(offset n) * model n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_assoc,score_step,offset,Nat.pow_add,model]
    have e := congrArg (fun v => 2^(width n)*v) (ih (advance h))
    dsimp only at e
    rw [Nat.mul_left_comm,Nat.mul_comm (2^(offset n)) _,Nat.mul_assoc]
    exact e

def simulate (b : Tape) : Nat → Log
  | 0 => start
  | n+1 =>
    let r := simulate b n
    r.write (b n && r.phase.allowed)

theorem simulate_same {a b : Tape} {n : Nat} (e : Agree n a b) :
    simulate a n = simulate b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [simulate,simulate,e n (by omega),ih (fun _ t => e _ (by omega))]

theorem fair (n : Nat) (h : Log → Nat) : model n h = each n (fun b => h (simulate b n)) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [model,ih,each_block n 1]
    congr 1
    funext a
    have e (b : Tape) : simulate (join n a b) (n+1) =
        (simulate a n).write (b 0 && (simulate a n).phase.allowed) := by
      rw [simulate,simulate_same (head n a b)]
      simp [join]
    simp only [each,e,push,Bool.false_and,Bool.true_and]
    rfl

end Rule30.Controlled.Exact.Lift
