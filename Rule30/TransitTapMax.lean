import Rule30.TransitTapMean

/-!
At width n no period exponent can exceed floor((n+2)/2)
for zero clock residue. The bound is attained simultaneously
on every starting tape.
-/
namespace Rule30.Controlled.Exact.Lift
open Arithmetic Codes

def Phase.room : Phase → Nat
  | .clear => 2
  | .one => 1
  | .blocked => 0

theorem Phase.budget (p : Phase) (b : Bool) (h : p.allowed = false → b = false) :
    2*b.toNat + (p.advance b).room ≤ p.room + 1 := by
  cases p <;> cases b <;> first | decide | exact False.elim (Bool.noConfusion (h rfl))

theorem room {b : Tape} {m : Nat} (h : Fits m b) :
    2*(report b m).count + (report b m).phase.room ≤ m+2 := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    have e := ih (fun n lt => h n (by omega))
    have q := Phase.budget (report b m).phase (b m) (by
      rw [report_allowed]
      exact h m (by omega))
    rw [report,Log.write]
    dsimp only
    omega

theorem maximum {m : Nat} {f : Transform} (u : Unitriangular f) (s : Signature m 0 f)
    (x : Tape) : 2 * exponent f x m ≤ m+2 := by
  have h := room (fits u ((flat_iff u).mpr s) x)
  rw [report_exponent] at h
  omega

def used (n : Nat) := decide (n=0 ∨ n%2=1)

def carry : Nat → Test
  | 0 => fun _ => true
  | n+1 => if used n then times (bit n) (carry n) else carry n

def addMask (n : Nat) : Test := if used n then carry n else fun _ => false

def fast (x : Tape) : Tape := fun n => x n ^^ addMask n x

theorem carry_small (n : Nat) : Small n (carry n) := by
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    rw [carry]
    split
    · exact (bit_small (by omega)).both (ih.mono (by omega))
    exact ih.mono (by omega)

theorem fast_toggle (n : Nat) : toggle fast n = addMask n := by
  funext x
  exact (show ∀ a b : Bool, ((a ^^ b) ^^ a) = b by decide) _ _

theorem fast_flat (m : Nat) : Flat m fast := by
  intro n _
  rw [fast_toggle,addMask]
  split
  next h =>
    match n with
    | 0 => exact carry_small _
    | 1 => exact carry_small _
    | j+2 =>
      have z : used (j+1) = false := by
        simp only [used,decide_eq_true_eq] at h
        simp [used];omega
      rw [carry,z,if_neg (by decide)]
      exact no_last (carry_small _)
  next => exact zero _

theorem fast_unit : Unitriangular fast := by
  intro x y i e
  have z := (fast_flat (i+1) i (by omega)).small x y e
  exact (show ∀ a b c d : Bool, (a ^^ c) = (b ^^ d) → (a ^^ b) = (c ^^ d) by decide) _ _ _ _ z

theorem fast_tap (x : Tape) (n : Nat) : tap fast x n = used n := by
  have e (j : Nat) : tap fast x j = total fast x j (addMask j) := by
    rw [← total_toggle,fast_toggle]
  have q (j : Nat) : total fast x j (carry j) = true := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have r := e j
      rw [carry,addMask] at *
      cases b : used j with
      | false =>
        rw [b,if_neg (by decide),total_zero] at r
        rw [ if_neg (by decide),sum_stay r,ih]
      | true =>
        rw [b,if_pos rfl,ih] at r
        rw [ if_pos rfl,sum_double (b:=times (bit j) (carry j)) fast_unit r
          ((bit_small (by omega)).both ((carry_small j).mono (by omega))),
          coefficient (carry_small j),ih]
  rw [e,addMask]
  cases used n <;> simp [q,total_zero]

theorem fast_exp (x : Tape) (n : Nat) : exponent fast x (n+1) = (n+3)/2 := by
  induction n with
  | zero => rw [exponent,fast_tap];rfl
  | succ n ih =>
    rw [exponent,ih,fast_tap]
    by_cases h : (n+1)%2=1
    · simp [used,h];omega
    simp [used,h];omega

/-- One word of zero clock residue gives the maximal period on
every input at once. -/
theorem sharp (n : Nat) :
    ∃ w : Transit.Word, w.length % 2^(n+1) = 0 ∧
      ∀ x, period (scan w) x (n+1) = 2^((n+3)/2) := by
  obtain ⟨w,z,s⟩ := (classification fast_unit).mp ((flat_iff fast_unit).mp (fast_flat (n+1)))
  rw [Nat.zero_mod] at z
  exact ⟨w,z,fun x => by
    rw [Same.period s (packet _) x (Nat.le_refl _),power,fast_exp]⟩

end Rule30.Controlled.Exact.Lift
