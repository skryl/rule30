import Rule30.TransitLift

/-!
Sum a Boolean toggle over one prefix orbit. A doubling at the last
cell turns this sum into the orbit sum of one Boolean difference.
-/
namespace Rule30.Controlled.Exact.Lift
open Arithmetic

def accum (a : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => accum a n ^^ a n

variable {n p : Nat} {f : Transform} {x : Tape} {b c : Test}

theorem accum_eq {u v : Nat → Bool} (e : ∀ i, i<p → u i = v i) : accum u p = accum v p := by
  induction p with
  | zero => rfl
  | succ p ih => rw [accum,accum,e p (by omega),ih (fun _ h => e _ (by omega))]

theorem accum_add (u : Nat → Bool) (p q : Nat) :
    accum u (p+q) = (accum u p ^^ accum (fun t => u (p+t)) q) := by
  induction q with
  | zero => simp [accum]
  | succ q ih => rw [← Nat.add_assoc,accum,ih,accum,Bool.xor_assoc]

theorem accum_xor (u v : Nat → Bool) (p : Nat) :
    accum (fun t => u t ^^ v t) p = (accum u p ^^ accum v p) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [accum,accum,accum,ih]
    exact (show ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) =
      ((a ^^ c) ^^ (b ^^ d)) by decide) _ _ _ _

theorem accum_false (p : Nat) : accum (fun _ => false) p = false := by
  induction p with
  | zero => rfl
  | succ p ih => rw [accum,ih];rfl

theorem accum_one (u : Nat → Bool) (h : 0<p) (o : u 0 = true)
    (z : ∀ i, 0<i → i<p → u i = false) : accum u p = true := by
  induction p with
  | zero => omega
  | succ p ih =>
    rw [accum]
    by_cases eq : p=0
    · subst p;rw [o];rfl
    rw [ih (by omega) (fun i a b => z i a (by omega)),z p (by omega) (by omega)]
    rfl

def total (f : Transform) (x : Tape) (n : Nat) (b : Test) :=
  accum (fun t => b (iterate f t x)) (period f x n)

theorem total_plus (f : Transform) (x : Tape) (n : Nat) (b c : Test) :
    total f x n (plus b c) = (total f x n b ^^ total f x n c) := accum_xor _ _ _

theorem total_zero (f : Transform) (x : Tape) (n : Nat) :
    total f x n (fun _ => false) = false := accum_false _

def toggle (f : Transform) (n : Nat) : Test := fun y => f y n ^^ y n

theorem total_toggle (f : Transform) (x : Tape) (n : Nat) :
    total f x n (toggle f n) = tap f x n := by
  have law (t : Nat) : accum (fun k => toggle f n (iterate f k x)) t =
      (iterate f t x n ^^ x n) := by
    induction t with
    | zero => simp [accum,iterate]
    | succ t ih =>
      rw [accum,ih,toggle,iterate]
      exact (show ∀ a b c : Bool, ((a ^^ b) ^^ (c ^^ a)) = (c ^^ b) by decide) _ _ _
  exact law _

theorem sum_double (u : Unitriangular f) (a : tap f x n = true) (s : Small (n+1) b) :
    total f x (n+1) b = total f x n (delta n b) := by
  rw [total,total,twice a,accum_add,← accum_xor]
  apply accum_eq
  intro t _
  rw [delta,s _ _ (opposite u a t)]

theorem sum_cancel (u : Unitriangular f) (a : tap f x n = true) (s : Small n b) :
    total f x (n+1) b = false := by
  rw [sum_double u a (s.mono (by omega)),delta_zero s,total_zero]

theorem sum_stay (a : tap f x n = false) (b : Test) :
    total f x (n+1) b = total f x n b := by rw [total,total,stay a]

def marker (n : Nat) (x : Tape) : Test :=
  fun y => decide (StripBits.number y n = StripBits.number x n)

theorem marker_small (n : Nat) (x : Tape) : Small n (marker n x) := by
  intro y z e
  rw [marker,marker,Codes.numeric.mpr e]

theorem sum_marker (u : Unitriangular f) (x : Tape) (n : Nat) :
    total f x n (marker n x) = true := by
  apply accum_one _ (positive _ _ _)
  · simp [marker,iterate]
  intro i hi lt
  simp only [marker,decide_eq_false_iff_not]
  exact fun e => (Nat.ne_of_gt hi) (first u (Codes.numeric.mp e) lt)

end Rule30.Controlled.Exact.Lift
