import Rule30.TransitSenseCone
import Rule30.TransitLagMask

/-!
At a level-n carry, the source has period 2^(n+1) and the boundary
bit changes polarity halfway through. At the first full return the
literal response functions of fixed receivers span *every* Boolean
predicate of the phase modulo 2^n. The span uses external XOR. A
linear test that detects at least one predicate must therefore detect
one single receiver, with no output combination needed.
-/
namespace Rule30.Transit.Sense
open Arithmetic (Tape)
open Time (Line)
open Ruler (frame)

structure Level (x : Row) (a : Int) (n : Nat) : Prop where
  flip : ∀ k, frame x (k+2^n) a = !frame x k a
  returns : ∀ k i, a ≤ i → frame x (k+2^(n+1)) i = frame x k i

variable {x : Row} {a : Int} {n : Nat} {r : Nat → Int}

theorem level (h : Front.Rays x 1 r) (n : Nat) : Level x (r n) n where
  flip k := by simpa only [Nat.one_mul] using h.flip n k
  returns k i hi := by
    have e := h.lower n
    simpa only [Nat.one_mul] using (h.shift (n+1) k).2 i (by omega)

/-- External Boolean linear span of the physical response truth tables. -/
inductive Span (x : Row) (a : Int) (n : Nat) : Line → Prop where
  | zero : Span x a n (fun _ => false)
  | actual {d : Nat} (lo : 2^n ≤ d) (hi : d < 2^(n+1)) (y : Tape) :
      Span x a n (output x a d y true (2^(n+1)))
  | add {u v : Line} : Span x a n u → Span x a n v → Span x a n (Time.sum u v)

theorem Span.cube (i d : Nat) (f : Tape → Line) (b : Tape)
    (each : ∀ y, Span x a n (f y)) :
    Span x a n (fun k => Integrals.cube i d (fun y => f y k) b) := by
  induction d generalizing f with
  | zero => exact each b
  | succ d ih =>
    exact ih (fun y => Time.sum (f y) (f (Integrals.flip y (i+2*d+1))))
      (fun y => (each _).add (each _))

theorem Span.column (x : Row) (a : Int) {j : Nat} (lt : j<2^n) :
    Span x a n (Time.diff (Time.change (signal x a)) j) := by
  let d := 2^(n+1)-(j+1)
  have e := Nat.two_pow_pos n
  have t : 2^(n+1)=2^n+2^n := by rw [Nat.pow_succ,Nat.mul_two]
  have lo : 2^n≤d := by unfold d;omega
  have hi : d<2^(n+1) := by unfold d;omega
  have eq : d+(j+1)=2^(n+1) := by unfold d;omega
  rw [← mixed x a (by omega : 0<d) eq]
  exact cube 0 d (fun y => output x a d y true (2^(n+1))) _ (actual lo hi)

/-- A lag mask on a line belongs to the span of its initial differences. -/
theorem Span.mask (f : Line) (w : List Bool)
    (all : ∀ j, j<w.length → Span x a n (Time.diff f j)) :
    Span x a n (Lag.read w f) := by
  suffices aux : ∀ d w, (w : List Bool).length=d → ∀ u,
      (∀ j, j<d → Span x a n (Time.diff u j)) → Span x a n (Lag.read w u) from
    aux _ w rfl f all
  intro d
  induction d with
  | zero =>
    intro v len u _
    rw [List.length_eq_zero_iff.mp len]
    exact zero
  | succ d ih =>
    intro v len u h
    obtain ⟨b,z,zl,rfl⟩ := Lag.decompose v len
    have rest := ih z zl (Time.change u) (fun j lt => by
      rw [← Time.diff_one]
      exact h _ (by omega))
    cases b with
    | false =>
      have e : Lag.read (Lag.lift false z) u=Lag.read z (Time.change u) := by
        funext t
        simp [Lag.lift_read]
      rwa [e]
    | true =>
      have e : Lag.read (Lag.lift true z) u=Time.sum u (Lag.read z (Time.change u)) := by
        funext t
        simp [Lag.lift_read,Time.sum]
      rw [e]
      exact (h 0 (by omega)).add rest

theorem Level.top (h : Level x a n) (k : Nat) :
    Time.diff (Time.change (signal x a)) (2^n-1) k=true := by
  have hp := Nat.two_pow_pos n
  rw [← Time.diff_one,show 2^n-1+1=2^n by omega,Time.frobenius,signal,signal,h.flip]
  simp

theorem Level.span (h : Level x a n) {f : Line} (p : Time.Repeat f (2^n)) :
    Span x a n f := by
  rw [← Lag.correct h.top p.cap]
  apply Span.mask
  intro j lt
  rw [Lag.solve_length] at lt
  have e := Nat.two_pow_pos n
  exact Span.column _ _ (by omega)

/-- A linear test detects a single physical response if it detects any
element of the span. The output of this receiver needs no decoding. -/
theorem Span.hit {f : Line} (s : Span x a n f) {L : Line → Bool}
    (linear : ∀ u v, L (Time.sum u v) = (L u ^^ L v)) (yes : L f=true) :
    ∃ d y, 2^n ≤ d ∧ d < 2^(n+1) ∧ L (output x a d y true (2^(n+1)))=true := by
  induction s with
  | zero =>
    have z : L (fun _ => false) = (L (fun _ => false) ^^ L (fun _ => false)) :=
      linear (fun _ => false) (fun _ => false)
    rw [yes] at z
    contradiction
  | actual lo hi y => exact ⟨_,y,lo,hi,yes⟩
  | @add u v _ _ left right =>
    rw [linear] at yes
    cases eq : L u with
    | true => exact left eq
    | false => exact right (by simpa [eq] using yes)

end Rule30.Transit.Sense
