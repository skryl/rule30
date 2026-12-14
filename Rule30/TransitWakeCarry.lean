import Rule30.TransitWakeCounter

/-!
Every released digit participates in higher updates. At a launch
spacing equal to its complement delay, the next protected digit
receives a signed controlled toggle and the following one a signed
AND-controlled toggle. These signs describe phases of the one
released orbit. Changing an input could change its higher wiring.
-/
namespace Rule30.Transit.Wake
open Carrier (ray)
open Arithmetic (Tape Agree)
open Ruler.Tapped.Flow (Bits Digital)

def launch (x : Row) (i : Nat) : Bits :=
  fun q k => phase x 0 (2^i*q) (i+k)

def signals (x : Row) (i : Nat) : Bits :=
  fun q k => ray x (clock i*q) (address x (i+k))

def mask (f : Bits) := f 1 1 ^^ f 0 1 ^^ f 0 0

variable {x : Row} {i s : Nat} {f : Bits}

theorem Mark.launch (h : Mark x s) (i : Nat) : Digital (Wake.launch x i) := by
  intro k q
  rw [Wake.launch,Wake.launch,Nat.mul_add,← Nat.pow_add]
  exact h.digital 0 _ _

theorem Mark.signals (h : Mark x s) (i q k : Nat) (late : wait (clock (i+k))≤clock i*q) :
    Wake.launch x i q k=Wake.signals x i q k := by
  rw [Wake.launch,h.actual _ _ _ (by rw [Nat.zero_add,← Nat.mul_assoc];exact late),
    Nat.zero_add,← Nat.mul_assoc]
  rfl

theorem carry (g : Digital f) (q : Nat) :
    f (q+1) 1=(f q 1 ^^ f q 0 ^^ mask f) := by
  induction q with
  | zero =>
    rw [mask]
    exact (show ∀ a b c : Bool, a=(b ^^ c ^^ (a ^^ b ^^ c)) by decide) _ _ _
  | succ q ih =>
    have e : f (q+2) 1= !f q 1 := g 1 q
    have u : f (q+1) 0= !f q 0 := g 0 q
    rw [e,u,ih]
    exact (show ∀ a b c : Bool, (!a)=(a ^^ b ^^ c ^^ (!b) ^^ c) by decide) _ _ _

theorem and_gate (g : Digital f) :
    ∃ l r z, ∀ q, f (q+1) 2 =
      (f q 2 ^^ (z ^^ ((f q 0 ^^ l) && (f q 1 ^^ r)))) := by
  obtain ⟨w,l,r,z,h⟩ := Lag.gate (Lag.lookup.odd g g 2)
    (show 0<1 by decide) (by decide)
  refine ⟨l,r,z,fun q => ?_⟩
  have e : Agree 2 (f q) (Lag.branch w 0 1 (f q 0) (f q 1)) := by
    intro k l
    rcases show k=0 ∨ k=1 by omega with rfl|rfl <;> rfl
  rw [← Lag.advance.follows g,Lag.advance,Lag.lookup.low _ _ _ _ _ e,h]

theorem Mark.carry (h : Mark x s) (i : Nat) :
    ∃ u l r z, ∀ q, wait (clock (i+2))≤clock i*q →
      let f := Wake.signals x i
      f (q+1) 0= !f q 0 ∧
      f (q+1) 1=(f q 1 ^^ f q 0 ^^ u) ∧
      f (q+1) 2=(f q 2 ^^ (z ^^ ((f q 0 ^^ l) && (f q 1 ^^ r)))) := by
  have d := h.launch i
  obtain ⟨l,r,z,a⟩ := and_gate d
  refine ⟨mask (Wake.launch x i),l,r,z,fun q lo => ?_⟩
  have eq (k : Nat) (u : k≤2) := h.signals i q k
    (Nat.le_trans (wait.mono (show i+k≤i+2 by omega)) lo)
  have next (k : Nat) (u : k≤2) := h.signals i (q+1) k
    (Nat.le_trans (wait.mono (show i+k≤i+2 by omega)) (show wait (clock (i+2))≤clock i*(q+1)
      by rw [Nat.mul_succ];omega))
  dsimp only
  rw [← eq 0 (by decide),← eq 1 (by decide),← eq 2 (by decide),
    ← next 0 (by decide),← next 1 (by decide),← next 2 (by decide)]
  exact ⟨d 0 q,Wake.carry d q,a q⟩

theorem Mark.free (h : Mark x s) (i n start : Nat) (w : Tape) :
    ∃ q, start≤q ∧ wait (clock (i+n))≤clock i*q ∧
      ∀ k, Agree n (Wake.signals x i (q+2^n*k)) w := by
  obtain ⟨q,_,eq⟩ := Lag.assign (h.launch i) n w
  let b := max start (wait (clock (i+n)))
  have m := Wake.late n q b
  have u := Nat.mul_le_mul_right (q+2^n*b) (clock.pos i)
  have a : wait (clock (i+n))≤clock i*(q+2^n*b) := by unfold b at *;omega
  refine ⟨q+2^n*b,by unfold b at *;omega,a,fun k j lt => ?_⟩
  have p := eq (b+k) j lt
  rw [Nat.mul_add (2^n),← Nat.add_assoc,h.signals] at p
  · exact p
  apply Nat.le_trans (wait.mono (show i+j≤i+n by omega))
  apply Nat.le_trans a
  exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)

theorem Written.launch {v : Tape} {b : Bool} {n : Nat} (h : Written x n i v b)
    (hi : 15≤site i) (k : Nat) :
    signals x i (2*k) 0=b ∧ signals x i (2*k+1) 0= !b := by
  have u := h.indices hi i (Nat.le_refl _)
  rw [signals,signals,Nat.add_zero,u,Nat.mul_succ,h.rail.flip,← Nat.mul_assoc,h.remember]
  exact ⟨rfl,rfl⟩

end Rule30.Transit.Wake
