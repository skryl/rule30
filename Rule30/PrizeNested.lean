import Rule30.PrizeBoundary

/-!
Three inner copies of the left integer dynamics for Problem 1.

In an alternating phase, remove the four low bits. The remaining
integer still evolves autonomously. Divisibility by 4 and 8 on its
even ticks detect the right-hand response and its gaps of two.
The projections at 8 and 12 work exactly when gaps of two and
three, respectively, are absent after short initial transients.
-/

namespace Rule30.Center.Nested
open Boundary Alt

variable {z k : Nat} {r : Nat → Bool}

/-- The left parity trace and the exclusion of consecutive high
responses are the only inputs needed for these projections. -/
structure Reads (z : Nat) (r : Nat → Bool) : Prop where
  low : ∀ k, (orbit z (2*k)).testBit 0 = !r k
  high : ∀ k, (orbit z (2*k+1)).testBit 0 = true
  apart : ∀ k, r k = true → r (k+1) = false

/-- The update of the high bits can ignore the low m bits exactly
when bit m is already high or its right neighbor is low. -/
private def free (z m : Nat) := z.testBit m || !(z.testBit (m-1))

private theorem free_iff (z m : Nat) (pos : 0 < m) :
    free z m = true ↔ (Boundary.next z >>> m) = Boundary.next (z >>> m) := by
  have low : free z m = true ↔
      (Boundary.next z >>> m).testBit 0 = (Boundary.next (z >>> m)).testBit 0 := by
    simp only [free,Boundary.next,Nat.testBit_shiftRight,Nat.testBit_xor,
      Nat.testBit_or,Nat.testBit_shiftLeft,Nat.add_zero,
      decide_eq_true (show m ≥ 1 by omega),Bool.true_and,
      show decide (0 ≥ (1:Nat)) = false by decide,Bool.false_and,Bool.or_false,
      Nat.add_comm 1 m,Bool.xor_right_inj]
    cases z.testBit m <;> cases z.testBit (m-1) <;> simp
  rw [low]
  constructor
  · intro same
    apply Nat.eq_of_testBit_eq
    intro j
    cases j with
    | zero => exact same
    | succ j =>
      simp only [Boundary.next,Nat.testBit_shiftRight,Nat.testBit_xor,
        Nat.testBit_or,Nat.testBit_shiftLeft,
        decide_eq_true (show m+(j+1) ≥ 1 by omega),
        decide_eq_true (show j+1 ≥ 1 by omega),Bool.true_and,
        show 1+(m+(j+1))=m+(1+(j+1)) by omega,
        show m+(j+1)-1=m+(j+1-1) by omega]
  · intro eq
    rw [eq]

-- The seven odd samples are high. The response determines the other seven.
private def samples (a b c d e f g : Bool) :=
  10922 + (!a).toNat + 4*(!b).toNat + 16*(!c).toNat + 64*(!d).toNat +
    256*(!e).toNat + 1024*(!f).toNat + 4096*(!g).toNat

/-- A small allowed set for the last hexadecimal digit. -/
def Digit (u : Nat) :=
  u % 16 = 1 ∨ u % 16 = 2 ∨ u % 16 = 4 ∨ u % 16 = 5 ∨ u % 16 = 8

private def Facts (z : Nat) (b c d e g : Bool) :=
  free z 4 = true ∧ free (Boundary.next z) 4 = true ∧
  ((z >>> 4) % 4 = 0 ↔ b = true) ∧
  ((z >>> 4) % 8 = 0 ↔ (b && d) = true) ∧
  free z 8 = !(b && d) ∧ free (Boundary.next z) 8 = !(c && e) ∧
  z.testBit 8 = (!(c ^^ e) && !(b && d)) ∧
  (Boundary.next z).testBit 8 = !(c && e) ∧
  ((z >>> 4) % 256 = 100 ↔ (b && e) = true) ∧
  (free z 12 && free (Boundary.next z) 12) = !(d && g) ∧
  Digit (z >>> 4)

private instance (z : Nat) (b c d e g : Bool) : Decidable (Facts z b c d e g) := by
  unfold Facts Digit
  infer_instance

private theorem table (a b c d e f g : Bool)
    (ab : a = true → b = false) (bc : b = true → c = false)
    (cd : c = true → d = false) (de : d = true → e = false)
    (ef : e = true → f = false) (fg : f = true → g = false) :
    Facts (decode 14 (samples a b c d e f g) 0) b c d e g := by
  decide +revert +kernel

private theorem positions (a b c d e f g : Bool) :
    let w := samples a b c d e f g
    w.testBit 0 = !a ∧ w.testBit 1 = true ∧
    w.testBit 2 = !b ∧ w.testBit 3 = true ∧
    w.testBit 4 = !c ∧ w.testBit 5 = true ∧
    w.testBit 6 = !d ∧ w.testBit 7 = true ∧
    w.testBit 8 = !e ∧ w.testBit 9 = true ∧
    w.testBit 10 = !f ∧ w.testBit 11 = true ∧
    w.testBit 12 = !g ∧ w.testBit 13 = true := by
  decide +revert +kernel

private theorem lift {b c d e g : Bool} (h : Facts (z % 2^14) b c d e g) :
    Facts z b c d e g := by
  have four : ((z % 2^14) >>> 4) % 4 = (z >>> 4) % 4 := by
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
    omega
  have eight : ((z % 2^14) >>> 4) % 8 = (z >>> 4) % 8 := by
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
    omega
  have byte : ((z % 2^14) >>> 4) % 256 = (z >>> 4) % 256 := by
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
    omega
  have digit : ((z % 2^14) >>> 4) % 16 = (z >>> 4) % 16 := by
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
    omega
  simp only [Facts,Digit,four,eight,byte,digit,free,Boundary.next,Nat.testBit_xor,Nat.testBit_or,
    Nat.testBit_shiftRight,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow] at h ⊢
  simpa using h

private theorem first (h : Reads z r) : Facts z (r 1) (r 2) (r 3) (r 4) (r 6) := by
  have tab := table _ _ _ _ _ _ _ (h.apart 0) (h.apart 1) (h.apart 2)
    (h.apart 3) (h.apart 4) (h.apart 5)
  apply lift
  have eq : decode 14 (samples (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6)) 0 = z % 2^14 := by
    apply decode_orbit
    obtain ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o⟩ :=
      positions (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6)
    intro t lt
    rcases (show t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨
        t=10 ∨ t=11 ∨ t=12 ∨ t=13 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact a.trans (h.low 0).symm
    · exact b.trans (h.high 0).symm
    · exact c.trans (h.low 1).symm
    · exact d.trans (h.high 1).symm
    · exact e.trans (h.low 2).symm
    · exact f.trans (h.high 2).symm
    · exact g.trans (h.low 3).symm
    · exact i.trans (h.high 3).symm
    · exact j.trans (h.low 4).symm
    · exact k.trans (h.high 4).symm
    · exact l.trans (h.low 5).symm
    · exact m.trans (h.high 5).symm
    · exact n.trans (h.low 6).symm
    · exact o.trans (h.high 6).symm
  rw [← eq]
  exact tab

private theorem orbit_add (z a b : Nat) : orbit (orbit z a) b = orbit z (a+b) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [orbit,ih,← Nat.add_assoc,orbit]

/-- Restart in any later low phase. -/
theorem Reads.later (h : Reads z r) (k : Nat) :
    Reads (orbit z (2*k)) (fun j => r (k+j)) := by
  constructor
  · intro j
    rw [orbit_add,← Nat.mul_add,h.low]
  · intro j
    rw [orbit_add,← Nat.add_assoc,← Nat.mul_add,h.high]
  · intro j on
    exact h.apart _ on

private theorem facts (h : Reads z r) (k : Nat) :
    Facts (orbit z (2*k)) (r (k+1)) (r (k+2)) (r (k+3)) (r (k+4)) (r (k+6)) :=
  first (h.later k)

private theorem two (h : Reads z r) (j : Nat) :
    (r j && r (j+2)) = true ↔ Gap r j 2 := by
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨by decide,a,b,fun t lo hi => ?_⟩
    rw [show t=j+1 by omega]
    exact h.apart _ a
  · intro g
    exact ⟨g.first,g.last⟩

/-- Discarding m low bits commutes with every iterate on this orbit. -/
def Projects (z m : Nat) := ∀ t, (orbit z t >>> m) = orbit (z >>> m) t

private theorem projects {m : Nat} (pos : 0 < m) :
    Projects z m ↔ ∀ t, free (orbit z t) m = true := by
  constructor
  · intro p t
    rw [free_iff _ _ pos,← orbit,p,p]
    rfl
  · intro ok t
    induction t with
    | zero => rfl
    | succ t ih => rw [orbit,orbit,(free_iff _ _ pos).mp (ok t),ih]

private theorem split (t : Nat) : ∃ k, t=2*k ∨ t=2*k+1 :=
  ⟨t/2,by omega⟩

/-- The first projection works even with arbitrarily many gaps of two. -/
theorem Reads.four (h : Reads z r) : Projects z 4 := by
  apply (projects (by decide)).mpr
  intro t
  obtain ⟨k,rfl|rfl⟩ := split t
  · exact (facts h k).1
  · exact (facts h k).2.1

/-- The responses are exactly the hits of the four-site projection
on even ticks, starting with response 1. -/
theorem Reads.response (h : Reads z r) (k : Nat) :
    orbit (z >>> 4) (2*k) % 4 = 0 ↔ r (k+1) = true := by
  rw [← h.four]
  exact (facts h k).2.2.1

/-- A gap of two is visible as one more low zero in the same iterate. -/
theorem Reads.gap (h : Reads z r) (k : Nat) :
    orbit (z >>> 4) (2*k) % 8 = 0 ↔ Gap r (k+1) 2 := by
  rw [← h.four,← two h]
  exact (facts h k).2.2.2.1

/-- Exact criterion for the second projection. -/
theorem Reads.eight (h : Reads z r) :
    Projects z 8 ↔ ∀ j, 0 < j → ¬Gap r j 2 := by
  rw [projects (by decide)]
  constructor
  · intro ok j pos g
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have v := ok (2*k)
    rw [(facts h k).2.2.2.2.1,(two h _).mpr g] at v
    contradiction
  · intro no t
    obtain ⟨k,rfl|rfl⟩ := split t
    · rw [(facts h k).2.2.2.2.1,Bool.not_eq_true',Bool.eq_false_iff]
      exact fun eq => no (k+1) (by omega) ((two h _).mp eq)
    · rw [orbit,(facts h k).2.2.2.2.2.1,Bool.not_eq_true',Bool.eq_false_iff]
      exact fun eq => no (k+2) (by omega) ((two h _).mp eq)

private theorem three (h : Reads z r) (j : Nat) :
    (r j && r (j+3)) = true ↔ Gap r j 3 := by
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨by decide,a,b,fun t lo hi => ?_⟩
    rcases (show t=j+1 ∨ t=j+2 by omega) with rfl|rfl
    · exact h.apart _ a
    · cases on : r (j+2) with
      | false => rfl
      | true =>
        have bad : r (j+3) = false := h.apart _ on
        exact b.symm.trans bad
  · intro g
    exact ⟨g.first,g.last⟩

/-- The three-cycle gap has a different signature on the first projection. -/
theorem Reads.gap_three (h : Reads z r) (k : Nat) :
    orbit (z >>> 4) (2*k) % 256 = 100 ↔ Gap r (k+1) 3 := by
  rw [← h.four,← three h]
  obtain ⟨_,_,_,_,_,_,_,_,sig,_⟩ := facts h k
  exact sig

private theorem twelve_pair (h : Reads z r) (k : Nat) :
    (free (orbit z (2*k)) 12 = true ∧ free (orbit z (2*k+1)) 12 = true) ↔
      ¬Gap r (k+3) 3 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,pair,_⟩ := facts h k
  rw [← Bool.and_eq_true,orbit,pair,Bool.not_eq_true',Bool.eq_false_iff,← three h]

/-- After removing twelve bits the only obstruction is a gap of
three starting at response index 3 or later. -/
theorem Reads.twelve (h : Reads z r) :
    Projects z 12 ↔ ∀ j ≥ 3, ¬Gap r j 3 := by
  rw [projects (by decide)]
  constructor
  · intro ok j late
    have v := (twelve_pair h (j-3)).mp ⟨ok _,ok _⟩
    rwa [Nat.sub_add_cancel late] at v
  · intro no t
    obtain ⟨k,rfl|rfl⟩ := split t
    · exact ((twelve_pair h k).mpr (no _ (by omega))).1
    · exact ((twelve_pair h k).mpr (no _ (by omega))).2

/-- Arithmetic version of the twelve-site criterion. -/
theorem Reads.third_threshold (h : Reads z r) :
    Projects z 12 ↔ ∀ k ≥ 2, orbit (z >>> 4) (2*k) % 256 ≠ 100 := by
  rw [h.twelve]
  constructor
  · intro no j late hit
    exact no _ (by omega : 3 ≤ j+1) ((h.gap_three j).mp hit)
  · intro no j late g
    apply no (j-1) (by omega)
    rw [h.gap_three,Nat.sub_add_cancel (by omega : 1 ≤ j)]
    exact g

/-- The complete set of even-tick residues allowed by the two
local parity conditions after dropping four bits. -/
theorem Reads.digits (h : Reads z r) (k : Nat) :
    Digit (orbit (z >>> 4) (2*k)) := by
  rw [← h.four]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,v⟩ := facts h k
  exact v

private theorem next_mod {x y n : Nat} (eq : x % 2^(n+1) = y % 2^(n+1)) :
    Boundary.next x % 2^n = Boundary.next y % 2^n := by
  have same (j : Nat) (lt : j < n+1) : x.testBit j = y.testBit j := by
    have v := congrArg (fun u : Nat => u.testBit j) eq
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true lt,Bool.true_and] using v
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases lt : j < n
  · rw [Boundary.next,Boundary.next,Nat.testBit_xor,Nat.testBit_xor,
      Nat.testBit_shiftRight,Nat.testBit_shiftRight,Nat.testBit_or,Nat.testBit_or,
      Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,same j (by omega),same (1+j) (by omega),
      same (j-1) (by omega)]
  · simp [lt]

-- These five low six-bit words combine the current low phase
-- with the first two bits of the four-site projection.
private def Aligned (z : Nat) :=
  z % 64 = 1 ∨ z % 64 = 21 ∨ z % 64 = 22 ∨ z % 64 = 37 ∨ z % 64 = 38

private def Step (z : Nat) :=
  Digit (z >>> 4) → Aligned z →
  free z 4 = true ∧ free (Boundary.next z) 4 = true ∧
  (Boundary.next z).testBit 0 = true ∧
  (z.testBit 0 = false → (Boundary.next (Boundary.next z)).testBit 0 = true) ∧
  Aligned (Boundary.next (Boundary.next z))

private theorem small_step : ∀ v : Fin 256, Step v.val := by
  unfold Step Digit Aligned
  decide +kernel

private theorem advance (z : Nat) : Step z := by
  have v : Step (z % 2^8) := small_step ⟨z % 2^8, Nat.mod_lt _ (by decide)⟩
  have a : ((z % 2^8) >>> 4) % 16 = (z >>> 4) % 16 := by
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
    omega
  have b : (z % 2^8) % 64 = z % 64 := by omega
  have c : Boundary.next (Boundary.next (z % 2^8)) % 64 =
      Boundary.next (Boundary.next z) % 64 :=
    next_mod (n:=6) (next_mod (Nat.mod_mod _ _))
  simp only [Step,Digit,Aligned,a,b,c] at v ⊢
  simp only [free,Boundary.next,Nat.testBit_xor,Nat.testBit_or,
    Nat.testBit_shiftRight,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow] at v ⊢
  simpa using v

/-- Exact scalar reformulation of the local conditions. Every orbit
in the five even-tick residues lifts back to a parity trace with
isolated low-phase events. This does not impose the right exterior. -/
theorem digits_iff (u : Nat) :
    (∀ k, Digit (orbit u (2*k))) ↔ ∃ z r, z >>> 4 = u ∧ Reads z r := by
  constructor
  · intro all
    let z := 16*u + if u%4=0 then 1 else 5
    have eq : z >>> 4 = u := by
      rw [Nat.shiftRight_eq_div_pow]
      unfold z
      split <;> omega
    have state (k : Nat) : (orbit z (2*k) >>> 4) = orbit u (2*k) ∧ Aligned (orbit z (2*k)) := by
      induction k with
      | zero =>
        refine ⟨eq,?_⟩
        have start : Digit u := all 0
        change Aligned z
        unfold Aligned z
        unfold Digit at start
        split <;> omega
      | succ k ih =>
        have ok := all k
        rw [← ih.1] at ok
        obtain ⟨a,b,_,_,last⟩ := advance _ ok ih.2
        rw [show 2*(k+1)=2*k+1+1 by omega,orbit,orbit,orbit,orbit,
          (free_iff _ _ (by decide)).mp b,(free_iff _ _ (by decide)).mp a,ih.1]
        exact ⟨rfl,last⟩
    refine ⟨z,fun k => !(orbit z (2*k)).testBit 0,eq,?_,?_,?_⟩
    · intro k
      simp
    · intro k
      have ok := all k
      rw [← (state k).1] at ok
      exact (advance _ ok (state k).2).2.2.1
    · intro k on
      have ok := all k
      rw [← (state k).1] at ok
      have high := (advance _ ok (state k).2).2.2.2.1 ((Bool.not_eq_true' _).mp on)
      rw [show 2*(k+1)=2*k+1+1 by omega,orbit,orbit,high]
      rfl
  · rintro ⟨z,r,rfl,h⟩
    exact h.digits

/-- The even parity of the second orbit reads the XOR of two
responses, complemented. Every odd parity is again high. -/
theorem Reads.inner_trace (h : Reads z r) (p : Projects z 8) (k : Nat) :
    (orbit (z >>> 8) (2*k)).testBit 0 = !(r (k+2) ^^ r (k+4)) ∧
    (orbit (z >>> 8) (2*k+1)).testBit 0 = true := by
  have ok := (projects (by decide)).mp p
  obtain ⟨a,b,c,d,_⟩ := (facts h k).2.2.2.2
  rw [← p,← p,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
    Nat.add_zero,orbit,c,d,← a,← b,ok,← orbit,ok,Bool.and_true]
  exact ⟨rfl,rfl⟩

private theorem avoid_of_odd (odd : ∀ k, (orbit z (2*k+1)).testBit 0 = true) :
    ∀ t, orbit z t % 4 ≠ 0 := by
  intro t hit
  obtain ⟨a,b⟩ := (Boundary.double_even _).mp hit
  change (orbit z (t+1)).testBit 0 = false at b
  obtain ⟨k,rfl|rfl⟩ := split t
  · rw [odd] at b
    contradiction
  · rw [odd] at a
    contradiction

/-- A second, strictly smaller positive integer fails the hitting
test whenever the eight-site projection works. -/
theorem Reads.smaller (h : Reads z r) (p : Projects z 8) :
    0 < z >>> 8 ∧ z >>> 8 < z ∧ ∀ t, orbit (z >>> 8) t % 4 ≠ 0 := by
  have odd (k : Nat) := (h.inner_trace p k).2
  have pos : 0 < z >>> 8 := by
    have v := odd 0
    by_cases e : z >>> 8 = 0
    · rw [e] at v
      contradiction
    omega
  refine ⟨pos,?_,avoid_of_odd odd⟩
  rw [Nat.shiftRight_eq_div_pow] at pos ⊢
  omega

/-- The descent cannot simply be repeated. A gap of three creates
two consecutive high responses on the projected orbit, which is
incompatible with an alternating Rule 30 column. -/
theorem Reads.inner_obstruction (h : Reads z r) (p : Projects z 8)
    (g : Gap r (k+2) 3) : ¬∃ s, Reads (z >>> 8) s := by
  rintro ⟨s,hs⟩
  have a := (h.inner_trace p k).1
  have b := (h.inner_trace p (k+1)).1
  rw [hs.low,g.first,g.zeros (k+4) (by omega) (by omega)] at a
  rw [hs.low,g.zeros (k+1+2) (by omega) (by omega),g.last] at b
  have on : s k = true := by simpa using a
  rw [hs.apart _ on] at b
  contradiction

/-- For any high response separated from the next by five cycles, the
low 16 bits one cycle before the first event are exactly 0x2541. -/
private theorem five (h : Reads z r) (g : Gap r 1 5) :
    z % 65536 = 9537 := by
  have a : r 0 = false := by
    cases e : r 0 with
    | false => rfl
    | true =>
      have bad := h.apart _ e
      rw [g.first] at bad
      contradiction
  have b := g.first
  have c := g.zeros 2 (by decide) (by decide)
  have d := g.zeros 3 (by decide) (by decide)
  have e := g.zeros 4 (by decide) (by decide)
  have f := g.zeros 5 (by decide) (by decide)
  have u : r 6 = true := g.last
  have v : r 7 = false := h.apart _ u
  have eq : decode 16 61435 0 = z % 2^16 := by
    apply decode_orbit
    intro t lt
    obtain ⟨j,rfl|rfl⟩ := split t
    · rw [h.low]
      rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 by omega)
        with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp only [a,b,c,d,e,f,u,v] <;> decide
    · rw [h.high]
      rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 by omega)
        with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact eq.symm.trans (by decide)

/-- Under a physical alternating phase, the hypothesis of this lemma
holds at arbitrarily late times for every row with a left edge. -/
theorem Reads.residue_five (h : Reads z r) (g : Gap r (k+1) 5) :
    orbit z (2*k) % 65536 = 9537 := by
  apply five (h.later k)
  exact ⟨by decide,g.first,g.last,fun j lo hi => g.zeros _ (by omega) (by omega)⟩

/-- Every encoded left ray in a physical alternating phase has the
response properties used above. -/
theorem phase_reads {x : Row} {i : Int} {T : Nat}
    (ph : Phase x i T) (code : Encodes (run x T) i z) : Reads z (q x i T) := by
  have off (t : Nat) (on : run (run x T) t i = true) :
      run (run x T) (t+1) i = false := by
    rw [← run_add] at on ⊢
    obtain ⟨k,rfl|rfl⟩ := split t
    · rw [(ph k).1] at on
      contradiction
    · rw [show T+(2*k+1+1)=T+2*(k+1) by omega,(ph (k+1)).1]
  have atBit (t : Nat) : (orbit z t).testBit 0 = run x (T+t) (i-1) := by
    rw [code.autonomous off t 0,← run_add,Int.natCast_zero,Int.sub_zero]
  constructor
  · intro j
    rw [atBit]
    exact (ph.left j).1
  · intro j
    rw [atBit,← Nat.add_assoc]
    exact (ph.left j).2
  · intro j on
    obtain ⟨d,g⟩ := ph.next on
    have := ph.bounds g
    exact g.zeros _ (by omega) (by omega)


/-- The second projection is equivalent to an arithmetic condition
on the first, without mentioning the right exterior. -/
theorem Reads.threshold (h : Reads z r) :
    Projects z 8 ↔ ∀ k, orbit (z >>> 4) (2*k) % 8 ≠ 0 := by
  rw [h.eight]
  constructor
  · intro no j hit
    exact no _ (by omega : 0 < j+1) ((h.gap j).mp hit)
  · intro no j pos g
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact no k ((h.gap k).mpr g)

/-- Any orbit with the repeated response gaps of an alternating
single-cell center can be restarted at residue 0x2541. Either the
four-site projection hits 8 arbitrarily late on even ticks, or the
eight-site projection gives a smaller obstruction to hitting 4. -/
theorem Reads.restart (h : Reads z r)
    (fives : ∀ N, ∃ j ≥ N, Gap r (j+1) 5) :
    ∃ w : Nat, w % 65536 = 9537 ∧ Projects w 4 ∧
      (∀ t, orbit w t % 4 ≠ 0) ∧
      (∀ k, Digit (orbit (w >>> 4) (2*k))) ∧
      (∀ N, ∃ j ≥ N, orbit w (2*j) % 65536 = 9537) ∧
      ((∀ N, ∃ j ≥ N, orbit (w >>> 4) (2*j) % 8 = 0) ∨
       (Projects w 8 ∧ 0 < w >>> 8 ∧ w >>> 8 < w ∧ ∀ t, orbit (w >>> 8) t % 4 ≠ 0)) := by
  have dichotomy : ∃ B : Nat, (∀ N, ∃ j ≥ N, orbit (z >>> 4) (2*j) % 8 = 0) ∨
      (∀ j ≥ B, orbit (z >>> 4) (2*j) % 8 ≠ 0) := by
    by_cases tail : ∃ B, ∀ j ≥ B, orbit (z >>> 4) (2*j) % 8 ≠ 0
    · obtain ⟨B,after⟩ := tail
      exact ⟨B,Or.inr after⟩
    refine ⟨0,Or.inl (fun N => ?_)⟩
    exact Classical.byContradiction fun none =>
      tail ⟨N,fun j late eq => none ⟨j,late,eq⟩⟩
  obtain ⟨B,alt⟩ := dichotomy
  obtain ⟨k,lo,g⟩ := fives B
  have later := h.later k
  refine ⟨orbit z (2*k),h.residue_five g,later.four,avoid_of_odd later.high,later.digits,?_,?_⟩
  · intro N
    obtain ⟨j,late,again⟩ := fives (k+N)
    refine ⟨j-k,by omega,?_⟩
    rw [orbit_add,← Nat.mul_add,Nat.add_sub_of_le (by omega : k ≤ j)]
    exact h.residue_five again
  have eq (j : Nat) : orbit (orbit z (2*k) >>> 4) (2*j) = orbit (z >>> 4) (2*(k+j)) := by
    rw [h.four,orbit_add,← Nat.mul_add]
  rcases alt with often | never
  · left
    intro N
    obtain ⟨j,late,hit⟩ := often (k+N)
    refine ⟨j-k,by omega,?_⟩
    rw [eq,Nat.add_sub_of_le (by omega : k ≤ j)]
    exact hit
  · right
    have p : Projects (orbit z (2*k)) 8 := by
      rw [later.threshold]
      intro j
      rw [eq]
      exact never _ (by omega)
    exact ⟨p,later.smaller p⟩

end Rule30.Center.Nested

namespace Rule30.Center
open Alt Boundary Nested

/-- A proposed period-two tail forces the arithmetic dichotomy
above, including infinitely many returns to one residue modulo 2^16. -/
theorem center_period_two_cuts {T : Nat} (rep : Repeats Counter.one 0 T 2) :
    ∃ w : Nat, w % 65536 = 9537 ∧ Projects w 4 ∧
      (∀ t, orbit w t % 4 ≠ 0) ∧
      (∀ k, Digit (orbit (w >>> 4) (2*k))) ∧
      (∀ N, ∃ j ≥ N, orbit w (2*j) % 65536 = 9537) ∧
      ((∀ N, ∃ j ≥ N, orbit (w >>> 4) (2*j) % 8 = 0) ∨
       (Projects w 8 ∧ 0 < w >>> 8 ∧ w >>> 8 < w ∧ ∀ t, orbit (w >>> 8) t % 4 ≠ 0)) := by
  obtain ⟨S,_,_,ph⟩ := phase single rep
  have pos : 0 < S := by
    by_cases eq : S = 0
    · subst S
      have bad : true = false := (ph 0).1
      contradiction
    omega
  obtain ⟨z,_,_,code⟩ := pack (single.after S) pos
  apply (phase_reads ph code).restart
  intro N
  obtain ⟨j,late,_,g⟩ := ph.fives single (N+1) (by omega) (by omega)
  refine ⟨j-1,by omega,?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]
  exact g

/-- It suffices to prove the hitting conjecture on one arithmetic
progression. In fact only the orbits revisiting it can matter. -/
theorem center_not_period_two_of_residue_hit {T : Nat}
    (hit : ∀ w : Nat, w % 65536 = 9537 → ∃ t, orbit w t % 4 = 0) :
    ¬ Repeats Counter.one 0 T 2 := by
  intro rep
  obtain ⟨w,residue,_,avoid,_⟩ := center_period_two_cuts rep
  obtain ⟨t,eq⟩ := hit w residue
  exact avoid t eq

/-- An alternative scalar target. Starting on one progression, escape
from the five allowed residues on any even tick would suffice. -/
theorem center_not_period_two_of_digit_escape {T : Nat}
    (escape : ∀ u : Nat, u % 4096 = 596 → ∃ k, ¬Digit (orbit u (2*k))) :
    ¬ Repeats Counter.one 0 T 2 := by
  intro rep
  obtain ⟨w,residue,_,_,digits,_⟩ := center_period_two_cuts rep
  have start : (w >>> 4) % 4096 = 596 := by
    rw [Nat.shiftRight_eq_div_pow]
    omega
  obtain ⟨k,bad⟩ := escape _ start
  exact bad (digits k)

end Rule30.Center
