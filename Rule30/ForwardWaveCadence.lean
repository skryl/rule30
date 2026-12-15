import Rule30.ForwardWaveStrip

/-!
A relay at a contact receives another westward message precisely at each
multiple of the contact interval. The first such message collides deeper,
so the next relay has at least twice the interval.
-/
namespace Rule30.ForwardWave
open Rotor.Front.Pair.Compass
open Queue (launch)
open CTS (Program)
open Pulse (Word)
open ForwardBounce (AtLevel)

def arrive (p : Program) (w : Word) (j s : Nat) :=
  openTo (flags p w s) (first p) (station p j)

def install (p : Program) (w : Word) (j s : Nat) :=
  breakAt (flags p w s) (first p) (station p j)

variable {w : Word} {j k s t n : Nat} {p : Program}

theorem atMost (u : AtLevel s k) : 2^j ∣ s ↔ j≤k := by
  obtain ⟨m,e⟩ := u
  rw [e]
  constructor
  · intro h
    by_cases v : j≤k
    · exact v
    have z := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : k+1≤j)) h
    rw [Nat.pow_succ] at z
    have := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos k) z
    omega
  intro v
  exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 v) _

theorem arrives : arrive p w j s ↔ 2^j ∣ launch 0 w+s := by
  obtain ⟨k,h⟩ := level w s
  rw [arrive,(collision h).bound (reaches p k),atMost h]
  constructor
  · intro v
    by_cases z : k<j
    · have := deeper p z;omega
    omega
  intro v
  by_cases z : j=k
  · rw [z];exact Nat.le_refl _
  exact Nat.le_of_lt (deeper p (by omega))

theorem installed : install p w j s ↔ AtLevel (launch 0 w+s) j := by
  refine ⟨fun u => ?_,fun h => collision h⟩
  obtain ⟨k,h⟩ := level w s
  have v := (only h p (reaches p j)).mp u
  have z : j=k := by
    by_cases a : k<j
    · have := deeper p a;omega
    by_cases a : j<k
    · have := deeper p a;omega
    omega
  rw [z]
  exact h

theorem cadence (u : install p w j s) (n : Nat) :
    arrive p w j (s+n) ↔ 2^j ∣ n := by
  rw [arrives,←Nat.add_assoc]
  exact (Nat.dvd_add_iff_right ((atMost (installed.mp u)).mpr (Nat.le_refl _))).symm

theorem firstAfter (u : install p w j s) :
    arrive p w j (s+2^j) ∧ ∀ n, 0<n → n<2^j → ¬ arrive p w j (s+n) := by
  refine ⟨(cadence u _).mpr (Nat.dvd_refl _),?_⟩
  intro n h g v
  have := Nat.le_of_dvd h ((cadence u _).mp v)
  omega

theorem next (u : install p w j s) (n : Nat) :
    ∃ k, j<k ∧ install p w k (s+2^j*(2*n+1)) := by
  obtain ⟨k,h⟩ := level w (s+2^j*(2*n+1))
  refine ⟨k,(atMost h).mp ?_,installed.mpr h⟩
  obtain ⟨m,e⟩ := installed.mp u
  rw [←Nat.add_assoc,e,←Nat.mul_add,Nat.pow_succ]
  exact ⟨m+n+1,by rw [show 2*m+1+(2*n+1)=2*(m+n+1) by omega,Nat.mul_assoc]⟩

theorem successor (u : install p w j s) :
    ∃ k, j<k ∧ install p w k (s+2^j) := by
  simpa using next u 0

theorem division (h : j<k) : 2^j ∣ 2^k ∧ (2:Nat)^j*2≤2^k :=
  ⟨Nat.pow_dvd_pow 2 (by omega),by
    rw [←Nat.pow_succ]
    exact Nat.le_of_dvd (Nat.two_pow_pos _) (Nat.pow_dvd_pow 2 h)⟩

/-- The receiver on the next ray has no sooner arrival, even when the
number of intermediate sites is arbitrarily large. -/
theorem spare (u : install p w k t) (h : j<k) (y : 0<n) (l : n≤2^j) :
    ¬ arrive p w k (t+n) := by
  have z := (division h).2
  exact (firstAfter u).2 n y (by omega)

theorem contactUnique (u : install p w j s) (v : install p w k s) : j=k := by
  have a := (atMost (installed.mp u)).mp (arrives.mp v.1)
  have b := (atMost (installed.mp v)).mp (arrives.mp u.1)
  omega

end Rule30.ForwardWave
