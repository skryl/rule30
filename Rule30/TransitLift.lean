import Rule30.TransitActionCodes

/-!
Read the first return of a fixed initial strip under repeated use of
a triangular action. Each extra cell either leaves the period intact
or doubles it. In the second case the two passes cover opposite values
of that cell over each earlier prefix.
-/
namespace Rule30.Controlled.Exact.Lift
open Arithmetic

def period (f : Transform) (x : Tape) : Nat → Nat
  | 0 => 1
  | n+1 =>
    let p := period f x n
    if iterate f p x n = x n then p else p+p

def tap (f : Transform) (x : Tape) (n : Nat) : Bool :=
  iterate f (period f x n) x n ^^ x n

variable {f : Transform} {x : Tape} {n t : Nat}

theorem stay (h : tap f x n = false) : period f x (n+1) = period f x n := by
  rw [period]
  exact if_pos ((show ∀ a b : Bool, (a ^^ b) = false → a=b by decide) _ _ h)

theorem twice (h : tap f x n = true) : period f x (n+1) = period f x n + period f x n := by
  rw [period]
  apply if_neg
  intro e
  simp [tap,e] at h

theorem positive (f : Transform) (x : Tape) (n : Nat) : 0 < period f x n := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih =>
    cases h : tap f x n with
    | false => rwa [stay h]
    | true => rw [twice h];omega

theorem returns (u : Unitriangular f) (x : Tape) (n : Nat) :
    Agree n (iterate f (period f x n) x) x := by
  induction n with
  | zero => intro i lt;omega
  | succ n ih =>
    intro i hi
    rw [period]
    split
    next e =>
      by_cases b : i=n
      · subst i;exact e
      exact ih i (by omega)
    next =>
      rw [iterate_add]
      by_cases b : i=n
      · subst i
        have z := u.power (period f x n) _ _ n ih
        exact (show ∀ a b c : Bool, (a ^^ b) = (b ^^ c) → a=c by decide) _ _ _ z
      exact ((u.power _).preserve ih i (by omega)).trans (ih i (by omega))

theorem again (u : Unitriangular f) (x : Tape) (n t : Nat) :
    Agree n (iterate f (period f x n+t) x) (iterate f t x) := by
  rw [iterate_add]
  exact (u.power _).preserve (returns u x n)

theorem first (u : Unitriangular f) (e : Agree n (iterate f t x) x)
    (lt : t < period f x n) : t = 0 := by
  induction n generalizing t with
  | zero => change t<1 at lt;omega
  | succ n ih =>
    have lo : Agree n (iterate f t x) x := fun _ hi => e _ (by omega)
    by_cases b : t < period f x n
    · exact ih lo b
    let r := t-period f x n
    have tr : t = period f x n+r := by unfold r;omega
    cases a : tap f x n with
    | false => rw [stay a] at lt;omega
    | true =>
      rw [twice a] at lt
      have p : Agree n (iterate f r x) x := by
        rw [tr] at lo
        exact fun _ hi => (again u x n r _ hi).symm.trans (lo _ hi)
      have z := ih p (by omega)
      rw [show t=period f x n by omega] at e
      have v := e n (by omega)
      simp [tap,v] at a

theorem opposite (u : Unitriangular f) (a : tap f x n = true) (t : Nat) :
    Agree (n+1) (iterate f (period f x n + t) x)
      (Transit.Integrals.flip (iterate f t x) n) := by
  intro i hi
  by_cases h : i=n
  · subst i
    rw [iterate_add,Transit.Integrals.flip,if_pos rfl]
    have q := u.power t _ _ n (returns u x n)
    rw [show (iterate f (period f x n) x n ^^ x n) = true from a] at q
    exact (show ∀ a b : Bool, (a ^^ b) = true → a= !b by decide) _ _ q
  simpa [Transit.Integrals.flip,h] using again u x n t i (by omega)

def exponent (f : Transform) (x : Tape) : Nat → Nat
  | 0 => 0
  | n+1 => exponent f x n + (tap f x n).toNat

theorem power (f : Transform) (x : Tape) (n : Nat) :
    period f x n = 2^(exponent f x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [exponent]
    cases h : tap f x n with
    | false => rw [stay h,ih];rfl
    | true => rw [twice h,ih];simp [Nat.pow_succ,Nat.mul_two]

def Same (m : Nat) (f g : Transform) : Prop := ∀ x, Agree m (f x) (g x)

variable {g : Transform} {m : Nat}

theorem Same.iter (h : Same m f g) (u : Unitriangular f) (x : Tape) (t : Nat) :
    Agree m (iterate f t x) (iterate g t x) := by
  induction t with
  | zero => intro _ _;rfl
  | succ t ih => exact fun i hi => (u.preserve ih i hi).trans (h _ i hi)

theorem Same.period (h : Same m f g) (u : Unitriangular f) (x : Tape) (l : n ≤ m) :
    Lift.period f x n = Lift.period g x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Lift.period,Lift.period,ih (by omega)]
    rw [h.iter u _ _ n (by omega)]

theorem Same.tap (h : Same m f g) (u : Unitriangular f) (x : Tape) (l : n < m) :
    Lift.tap f x n = Lift.tap g x n := by
  rw [Lift.tap,Lift.tap,h.period u x (by omega),h.iter u _ _ n l]

end Rule30.Controlled.Exact.Lift
